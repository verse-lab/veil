"""Specialize the guarded assignments exported by Lean for Linux C, x86-64 and AArch64."""

import math
from pathlib import Path


def template(arch):
    source = Path(__file__).with_name(f"{arch}.lean").read_text()
    program = source.split("⸨prog|", 1)[1].split("⸩", 1)[0].strip().splitlines()
    if program[0] != "action_step:" or program[-1].strip() != "ret":
        raise ValueError(f"Unexpected {arch} program layout")
    return "\n".join(program[1:])


def specialize(body, rule):
    for key in "gvwb":
        value = rule[key]
        body = body.replace(f"❰.int64 (.ofBitVec {key})❱", hex(value))
        short = f"❰.int64 (.ofBitVec (imm32 {key}))❱"
        if short in body and value >= 1 << 31:
            raise ValueError("Immediate exceeds the positive signed 32-bit range")
        body = body.replace(short, hex(value))
        for shift in range(0, 64, 16):
            body = body.replace(f"❰chunk {key} {shift}❱", hex((value >> shift) & 0xffff))
    if "❰" in body:
        raise ValueError("Unrecognized Kraken immediate")
    return body


def function(name, body):
    return f""".globl {name}
.type {name}, %function
{name}:
{body}
.size {name}, .-{name}
"""


def assembly(arch, rules):
    # Keep callable copies of the precise Kraken leaves for differential testing.
    # The inlined version and the stores in expand are outside those proofs.
    body = template(arch)
    leaves = []
    inline = []
    if arch == "Arm64":
        inline.extend(["  mov x9, x0", "  mov x10, x1"])
    for i, rule in enumerate(rules):
        leaf = specialize(body, rule)
        leaves.append(function(f"rule_{i}", leaf))
        step = leaf.rsplit("\n", 1)[0]  # Omit only the final ret.
        if arch == "Arm64":
            # The leaf uses x0 through x4. Post-increment avoids an offset limit.
            inline.extend(["  mov x0, x9", step, "  str x0, [x10], #8"])
        else:
            # The leaf preserves both arguments in %rdi and %rsi.
            inline.extend([step, f"  movq %rax, {8 * i}(%rsi)"])
    inline.append("  ret")
    return "\n".join([".text", function("expand", "\n".join(inline)), *leaves,
                      '.section .note.GNU-stack,"",%progbits', ""])


def c_source(rules):
    # Mirror the scalar Clight actionStep, with a distinct name for each
    # specialization so the test harness can link these alongside the assembly.
    leaves = []
    calls = []
    for i, rule in enumerate(rules):
        g, v, w, b = (f"{rule[k]:#x}ULL" for k in "gvwb")
        leaves.append(f"""static inline unsigned long long c_rule_{i}(unsigned long long x) {{
  if ((x & {g}) == {v})
    return (x & {w}) | {b};
  else
    return 0xffffffffffffffffULL;
}}
""")
        calls.append(f"  out[{i}] = c_rule_{i}(x);")
    return "\n".join([*leaves, "void expand(unsigned long long x, unsigned long long *out) {",
                      *calls, "}", ""])


def header(model):
    rules = model["rules"]
    cells = model["cells"]
    states = math.prod(c["size"] for c in cells)
    if not 0 < states < 1 << 64:
        raise ValueError("Invalid state count for a 64-bit rank")
    labels = ", ".join(str(r["label"]) for r in rules)
    names = [f"rule_{i}" for i in range(len(rules))]
    declarations = "\n".join(f"unsigned long long {f}(unsigned long long);" for f in names)
    # Mixed radix, with the first cell changing fastest. Skip singleton fields.
    pack = []
    for c in cells:
        if not (0 <= c["shift"] <= c["shift"] + c["bits"] <= model["width"] <= 64
                and 1 <= c["size"] <= 1 << c["bits"]):
            raise ValueError(f"Invalid cell layout: {c}")
        if c["size"] > 1:
            pack.append(f'  x |= (rank % {c["size"]}ULL) << {c["shift"]};')
            pack.append(f'  rank /= {c["size"]}ULL;')
    packing = "\n".join(pack) or "  (void)rank;"
    return f"""#pragma once
#define RULES {len(rules)}
#define LABELS {len(model["labels"])}
static const unsigned rule_label[RULES] = {{{labels}}};
static const unsigned long long STATES = {states}ULL;
void expand(unsigned long long x, unsigned long long *out);

static inline unsigned long long pack(unsigned long long rank) {{
  unsigned long long x = 0;
{packing}
  return x;
}}

#ifdef TEST_LEAVES
typedef unsigned long long (*RuleFn)(unsigned long long);
{declarations}
static RuleFn const leaves[RULES] = {{{", ".join(names)}}};
#endif
"""


def emit(model: dict, directory: Path):
    """Write all backends for one model, preserving the original rule order."""
    rules = model["rules"]
    for r in rules:
        if not 0 <= r["label"] < len(model["labels"]):
            raise ValueError("Rule label outside the label table")
        if any(not 0 <= r[k] < 1 << 64 for k in "gvwb"):
            raise ValueError("Expected unsigned 64-bit literals")
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "model.h").write_text(header(model))
    (directory / "actions.c").write_text(c_source(rules))
    (directory / "x86_64.s").write_text(assembly("X64", rules))
    if model["width"] <= 31:
        (directory / "short_x86_64.s").write_text(assembly("ShortX64", rules))
    (directory / "aarch64.s").write_text(assembly("Arm64", rules))
