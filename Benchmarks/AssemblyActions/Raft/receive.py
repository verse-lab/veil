"""Generate Raft's two assembly receive routines and their Kraken proof steps.

The policy lives in Receive.lean. Each node is one load/compare branch
or a return delta. The proof for a node executes its linked instructions
and invokes the two already-proved children. A change to the policy that
doesn't fit this small grammar is rejected before assembly.
"""

from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MESSAGE = "count kind sent sender last index grant prev prior entries first committed success matched".split()
RECIPIENT = "current role size tail voted known commit next".split()
FIELDS = {field: (i, j * 8) for i, row in enumerate([MESSAGE, RECIPIENT])
          for j, field in enumerate(row)}
GUARDS = {
    "previous": {"nonzero": "d.prev ≠ 0", "valid": "¬ d.size < d.prev"},
    "checkPrev": {"valid": "¬ d.size < d.prev"},
    "sameEntry": {"inRange": "d.prev < d.size"},
}


def policy():
    text = (HERE / "Receive.lean").read_text().split("namespace Policy\n")[1].split("end Policy")[0]
    nodes = {}
    for line in text.splitlines():
        if not line.startswith("def "):
            continue
        leaf = re.fullmatch(r"def (\w+)(?: \(d : Data\))? : Delta := \((\d+),(.+)\)", line)
        if leaf:
            nodes[leaf[1]] = leaf[2], leaf[3]
            continue
        node = re.fullmatch(r"def (\w+) \(d : Data\) := if d\.(\w+) ([=<]) (?:d\.)?(\w+) "
                            r"then (\w+)(?: d)? else (\w+)(?: d)?", line)
        if not node or node[5] not in nodes or node[6] not in nodes:
            raise ValueError(f"unknown receive policy node {line}")
        nodes[node[1]] = node[2], node[3], node[4], node[5], node[6]
    return nodes


def label(name):
    return f"rx_{name}"


def procedure(arch):
    x86 = arch == "X64"
    nodes = policy()
    ptr, recipient, log, left, right, status, payload = (
        ("%rdi", "%rsi", "%rdx", "%r8", "%r9", "%rax", "%rdx") if x86 else
        ("x0", "x1", "x2", "x3", "x4", "x0", "x1"))

    def load(field, reg):
        if field.isdigit():
            return [f"movq ${field}, {reg}" if x86 else f"mov {reg}, #{field}"]
        index, off = FIELDS[field]
        base = [ptr, recipient][index]
        if x86:
            return [f"movq {off or ''}({base}), {reg}"]
        return [f"ldr {reg}, [{base}, #{off}]" if off else f"ldr {reg}, [{base}]"]

    def block(node):
        if len(node) == 2:
            tag, value = node
            if value in ("0", "1"):
                out = load(value, payload)
            elif value == "d.prev+d.entries":
                out = load("prev", payload) + load("entries", right)
                out += [f"addq {right}, {payload}" if x86 else f"add {payload}, {payload}, {right}"]
            else:
                field, op = {"d.matched+1": ("matched", "add"), "d.next-1": ("next", "sub")}[value]
                out = load(field, payload)
                out += [f"{op}q $1, {payload}" if x86 else f"{op} {payload}, {payload}, #1"]
            return out + load(tag, status) + ["jmp rx_emit" if x86 else "b rx_emit"]
        a, op, b, yes, no = node
        if a in ("before", "after"):
            out = load("prev", left)
            if a == "before":
                out += [f"subq $1, {left}" if x86 else f"sub {left}, {left}, #1"]
            if x86:
                out += [f"shlq $4, {left}", f"addq {log}, {left}", f"movq ({left}), {left}"]
            else:
                out += [f"add {left}, {log}, {left}, lsl #4", f"ldr {left}, [{left}]"]
        else:
            out = load(a, left)
        if not b.isdigit():
            out += load(b, right)
        if x86:
            arg = f"${b}" if b.isdigit() else right
            out += [f"cmpq {arg}, {left}", f"{'jz' if op == '=' else 'js'} {label(yes)}",
                    f"jmp {label(no)}"]
        else:
            if b != "0":
                arg = f"#{b}" if b.isdigit() else right
                out += [f"{'eor' if op == '=' else 'sub'} {left}, {left}, {arg}"]
            if op == "<":
                out += [f"orr {left}, xzr, {left}, lsr #63"]
            out += [f"{'cbz' if op == '=' else 'cbnz'} {left}, {label(yes)}", f"b {label(no)}"]
        return out

    code = ["raft_receive:"]
    if x86:
        code.extend(["  movq %rdi, %rcx", "  movq %rsi, %r10", "  movq %rdx, %r11",
                     "rx_loop:", "  cmpq $0, %r10", "  jz rx_return", "  movq (%rcx), %rdi",
                     "  movq 8(%rcx), %rsi", "  movq 16(%rcx), %rdx"])
    else:
        code.extend(["  mov x5, x0", "  mov x6, x1", "  mov x7, x2",
                     "rx_loop:", "  cbz x6, rx_return", "  ldr x0, [x5]",
                     "  ldr x1, [x5, #8]", "  ldr x2, [x5, #16]"])
    for name in reversed(nodes):
        code.append(label(name) + ":")
        code.extend("  " + inst for inst in block(nodes[name]))
    code.append("rx_emit:")
    if x86:
        code.extend(["  movq %rax, (%r11)", "  movq %rdx, 8(%r11)", "  addq $24, %rcx",
                     "  addq $16, %r11", "  subq $1, %r10", "  jmp rx_loop"])
    else:
        code.extend(["  str x0, [x7]", "  str x1, [x7, #8]", "  add x5, x5, #24",
                     "  add x7, x7, #16", "  sub x6, x6, #1", "  b rx_loop"])
    code.extend(["rx_return:", "  ret"])
    return "\n".join(code) + "\n"


def proof(arch):
    x86 = arch == "X64"
    nodes = policy()
    template = (HERE / "ReceiveProof.lean.in").read_text()
    out = []
    for name, node in nodes.items():
        out.append(node_proof(name, node, x86))
    return template.replace("@BRANCHES@", "\n".join(out))


def node_proof(name, node, x86):
    lines = []
    emit = lines.append
    signature = " d" if len(node) == 5 or node[1].startswith("d.") else ""
    read = "_read" if len(node) == 2 and node[1] in ("0", "1") else "read"
    fit = "_fit" if len(node) == 2 else "fit"
    emit(f"private theorem do_{name} ({read} : Read orig.dmem p q log d) ({fit} : Fits d)")
    for var, condition in GUARDS.get(name, {}).items():
        emit(f"    ({var} : {condition})")
    if name == "retry":
        emit("    (large : ¬ d.next < 2)")
    emit(f"    (s : MachineState) (inv : active orig src count dst p q log @pc:{label(name)}@ s) :")
    emit(f"    Eventually (step1 code.toExecutable) (done orig src count dst (Policy.{name}{signature})) s := by")
    emit("  rcases s with ⟨b,pc⟩")
    emit("  rcases inv with ⟨hpc, hm, fr, hp, hq, hl⟩")
    emit("  dsimp only at hpc hm hp hq hl")
    emit("  subst pc")
    if len(node) == 2 and node[1] in ("0", "1"):
        emit("  sym only => kstep 3; tactic =>")
        emit("  exact .done _ ⟨rfl, hm, fr, rfl, rfl⟩")
        return "\n".join(lines)+"\n"

    def read(field, alias, args=""):
        emit(f"  have {alias}cel := read.{field}{args}")
        emit(f"  rw [← hm] at {alias}cel")
        emit(f"  obtain ⟨_, {alias}⟩ := {alias}cel")

    def mem(field, alias, n=1):
        p = "hp" if FIELDS[field][0] == 0 else "hq"
        emit(f"  kstep {n}")
        emit(f"  case h_mem => tactic => simp (config := {{zetaDelta := true}}) [{p}]; exact {alias}")
        emit("  case h_len => exact Int.toBytes_length _ _")

    if len(node) == 2:
        _, value = node
        a = value[2:].split("+")[0].split("-")[0]
        read(a, "lhs")
        if value == "d.prev+d.entries":
            read("entries", "rhs")
        emit("  sym only =>")
        mem(a, "lhs")
        if value == "d.prev+d.entries":
            mem("entries", "rhs")
        emit("  kstep 3")
        emit("  tactic =>")
        emit("  refine .done _ ⟨rfl, hm, fr, rfl, ?_⟩")
        emit(f"  simp (config := {{zetaDelta := true}}) [Policy.{name}, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]")
        if x86:
            emit("  simp only [wordMod]")
        if name == "retry":
            emit("  exact predecessor _ (by omega)")
        else:
            emit("  simp [word, BitVec.ofNat_add, BitVec.add_comm]" if x86 else
                 "  simp [word, BitVec.ofNat_add]")
        return "\n".join(lines)+"\n"

    a, op, b, yes, no = node
    if a in ("before", "after"):
        read("prev", "idx")
        read(a, "lhs", " nonzero valid" if a == "before" else " inRange")
    else:
        read(a, "lhs")
    if not b.isdigit():
        read(b, "rhs")
    emit("  sym only =>")
    if a in ("before", "after"):
        mem("prev", "idx")
        if x86:
            emit(f"  kstep {2 if a == 'before' else 1}; tactic =>")
            emit("  rename_i shift")
            emit("  simp only [show shift = 4 by rfl, Kraken.Effects.All, ite_false, ite_true,")
            emit("    show (4 == 0) = false by decide, show (4 == 1) = false by decide, Bool.false_eq_true,")
            emit("    show 4 < 64 by decide]")
            emit("  intro _ _")
            emit("  sym only =>")
        emit(f"  kstep {3 if not x86 and a=='before' else 2}")
        emit("  case h_mem =>")
        emit("    tactic =>")
        emit("    simp (config := {zetaDelta := true}) [hl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]")
        if x86:
            if a == "before":
                emit("    rw [priorIndex d.prev nonzero]")
            emit("    rw [index log]")
        else:
            emit("    rw [beforeArm log _ nonzero]" if a == "before" else "    rw [indexArm log]")
        emit("    exact lhs")
        emit("  case h_len => exact Int.toBytes_length _ _")
    else:
        mem(a, "lhs")
    if not b.isdigit():
        mem(b, "rhs")
    count = 2 if x86 else (3 if op == "<" else (1 if b == "0" else 2))
    emit(f"  kstep {count}")
    emit("  tactic =>")
    emit("  rename_i v" + (" _" if x86 else ""))
    cond = f"d.{a} {op} " + (b if b.isdigit() else f"d.{b}")
    branch = ("(v == BitVec.zero 64)" if x86 else "(v == 0)") if op == "=" else (
              "v.msb" if x86 else "(v != 0)")
    emit(f"  have test : {branch} = true ↔ {cond} := by")
    extra = ""
    if op == "=":
        extra = ", BitVec.zero, BitVec.sub_eq_iff_eq_add" if x86 else (
            ", BitVec.xor_eq_zero_iff" if b != "0" else "")
    if x86 and op == "=" and b == "0":
        extra = ", BitVec.zero"
    emit("    simp (config := {zetaDelta := true}) [BitVec.ofInt_ofBytes_toBytes 64 8 rfl" + extra + "]")
    if x86:
        emit("    simp only [wordMod]")
    fn = "eqWord" if op == "=" else ("RaftCommit.sign" if x86 else "RaftCommit.shifted")
    limit = f"(by decide : {b} < 2^63)" if b.isdigit() else f"fit.{b}"
    emit(f"    exact {fn} fit.{a} {limit}")
    emit(f"  simp only [Policy.{name}, test]")
    emit(f"  by_cases holds : {cond}")
    for child,truth,steps in [(yes,"true",0),(no,"false",1)]:
        emit(f"  · simp only [holds, ite_{truth}]")
        emit(f"    sym only => kstep {steps}; tactic =>")
        extra = {"checkPrev":" holds", "previous":" holds valid", "sameEntry":" holds",
                 "retry":" holds"}.get(child, "")
        emit(f"    exact do_{child} read fit{extra} _ ⟨rfl, hm, fr, hp, hq, hl⟩")
    return "\n".join(lines)+"\n"
