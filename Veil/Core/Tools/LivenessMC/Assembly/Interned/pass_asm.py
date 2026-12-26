"""Emit the same iterative Streett pass for SysV x86-64 or AAPCS64."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PASS = """phase root rootsEnd base top framesEnd next liveEnd liveSize edges marks
          capacity cycle full spec options groups committed allOptions explored selection"""
FRAME = "low mask cursor size row labels slot incoming pos free"
JOB = PASS + """ head tail generation fresh freshEnd saved savedEnd buckets
                maxSlice input rowCount first"""
OFFSETS = {field: 8 * i for fields in (JOB, FRAME) for i, field in enumerate(fields.split())}


def emit(arch, program="Pass.txt", prefix="pass"):
    x86 = arch == "X64"
    regs = ("%rdi %rsi %rdx %rcx %r8 %r9 %rax %rdx %r10 %rbx %r12" if x86
            else "x0 x1 x2 x3 x4 x5 x0 x1 x10 x19 x20")
    names = dict(zip("ABCDEGRSXPF", regs.split(), strict=True))
    out = []

    def op(text):
        out.append("  " + text)

    def val(a):
        if a.isdecimal():
            return ("$" if x86 else "#") + a
        return names[a]

    for raw in (HERE / program).read_text().splitlines():
        line = raw.partition("#")[0].strip()
        if not line:
            continue
        if line.endswith(":"):
            out.append(line if line == f"lasso_{prefix}:" else prefix + "_" + line)
            continue
        cmd, *args = line.split()
        if cmd == "enter":
            # 24 bytes after the return address give a 16-byte aligned stack.
            if x86:
                op("subq $24, %rsp")
                op("movq %rbx, 0(%rsp)")
                op("movq %r12, 8(%rsp)")
            else:
                op("sub sp, sp, #32")
                op("str x19, [sp]")
                op("str x20, [sp, #8]")
                op("str x30, [sp, #16]")
        elif cmd == "leave":
            if x86:
                op("movq 0(%rsp), %rbx")
                op("movq 8(%rsp), %r12")
                op("addq $24, %rsp")
            else:
                op("ldr x30, [sp, #16]")
                op("ldr x20, [sp, #8]")
                op("ldr x19, [sp]")
                op("add sp, sp, #32")
            op("ret")
        elif cmd == "call":
            op(("callq " if x86 else "bl ") + "lasso_" + args[0])
        elif cmd == "jmp":
            op(("jmp " if x86 else "b ") + prefix + "_" + args[0])
        elif cmd in ("eq", "ne", "lt"):
            a, b = map(val, args[:2])
            label = prefix + "_" + args[2]
            if x86:
                op(f"cmpq {b}, {a}")
                op(dict(eq="jz ", ne="jnz ", lt="js ")[cmd] + label)
            else:
                op(f"sub x11, {a}, {b}")
                if cmd == "lt":
                    op("orr x11, xzr, x11, lsr #63")
                op(("cbz" if cmd == "eq" else "cbnz") + " x11, " + label)
        elif cmd in ("load", "store"):
            base, off, data = args[1:] + args[:1] if cmd == "load" else args
            n = int(off) if off.isdecimal() else OFFSETS[off]
            reg = val(data)
            if x86:
                addr = f"{n}({val(base)})"
                op(f"movq {addr}, {reg}" if cmd == "load" else f"movq {reg}, {addr}")
            else:
                op(("ldr " if cmd == "load" else "str ") + f"{reg}, [{val(base)}, #{n}]")
        elif cmd in ("mov", "add", "sub", "shl", "shr"):
            a, b = map(val, args)
            if x86:
                op(f"{cmd}q {b}, {a}")
            elif cmd == "mov":
                op(f"mov {a}, {b}")
            elif cmd in ("shl", "shr"):
                shift = "lsl" if cmd == "shl" else "lsr"
                op(f"orr {a}, xzr, {a}, {shift} {b}")
            else:
                op(f"{cmd} {a}, {a}, {b}")
        else:
            raise ValueError(line)
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    import sys
    print(emit(sys.argv[1]), end="")
