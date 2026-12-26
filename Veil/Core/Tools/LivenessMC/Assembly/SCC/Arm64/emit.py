"""Generate the AArch64 implementation of the SCC machine and its Kraken proof."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from program import labels, ops, reg

registers = {name: f"x{index}" for index, name in enumerate("bvtnaijxy")}


def operand(arg):
    return registers.get(arg, f"#{int(arg)}" if arg.isdecimal() else arg)


def assemble(op):
    code, *args = op
    values = list(map(operand, args))
    if code == "mov" and args[1] == "2013265921":
        dst = values[0]
        return [f"orr {dst}, xzr, #2013265920", f"add {dst}, {dst}, #1"]
    if code == "mov":
        return [f"mov {values[0]}, {values[1]}"]
    if code in ("add", "and"):
        dst, src = values
        return [f"{code} {dst}, {dst}, {src}"]
    if code in ("load", "store"):
        if code == "load":
            instr = "ldr"
            reg, key, off = values
        else:
            instr = "str"
            key, off, reg = values
        return [f"add x9, x0, {key}, lsl #3", f"{instr} {reg}, [x9, {off}]"]
    if code in ("je", "jne"):
        lhs, rhs, label = values
        jump = "cbz" if code == "je" else "cbnz"
        if rhs == "#0":
            return [f"{jump} {lhs}, {label}"]
        return [f"eor x9, {lhs}, {rhs}", f"{jump} x9, {label}"]
    if code == "js":
        lhs, rhs, label = values
        return [f"sub x9, {lhs}, {rhs}", "orr x9, xzr, x9, lsr #63", f"cbnz x9, {label}"]
    if code == "jmp":
        return [f"b {args[0]}"]
    if code == "edge":
        return ["b lasso_edge", "lasso_resume:", "mov x8, #0"]
    if code == "ret":
        return ["mov x0, x1", "mov x1, x2", "ret"]
    raise ValueError(op)


lines = []
pcs = []
for index, op in enumerate(ops):
    pcs.append(len(lines))
    for label, target in labels.items():
        if target == index and label != "lasso_resume":
            lines.append(label + ":")
    for line in assemble(op):
        lines.append(line if line.endswith(":") else "  " + line)
lines.append("lasso_edge:")


def sim(index, op):
    code, *args = op
    n = len(assemble(op))
    mem = code in ("load", "store")
    plugin = " (provider : ProvidesWithPrivate step edges orig I)" if code == "edge" else ""
    witness = " w" if mem else ""
    cell = " ⟨_, hcell⟩" if mem else ""
    proof = f"""
-- {' '.join(op)}
private theorem check{index}{plugin} : Sim (cpuFor step orig) edges {index} op{index} I := by
  rintro r m ⟨t, pc⟩{witness} ⟨hpc, hm, fr, hb, hv, ht, hn, ha, hi, hj, hx, hy⟩{cell}
  change pc = LaceImage.code.toExecutable.addrOf {pcs[index]} at hpc
  dsimp only at hm hb hv ht hn ha hi hj hx hy
  subst pc m
  dsimp only [cpuFor]
"""
    if code == "edge":
        return proof + """  intro F framed
  refine eventually_trans _ (request orig ⟨r.b,r.v,r.t,r.n,r.a⟩ r.i r.j r.x r.y t.dmem) _ _ ?_ ?_
  · apply lift
    clear lift
    sym => kstep 1; tactic =>
    exact .done _ ⟨rfl, rfl, fr, ⟨hb, hv, ht, hn, ha⟩, hi, hj, hx, hy⟩
  intro u hu
  refine eventually_trans _ _ _ _ (provider _ _ _ _ _ _ _ hu F framed) ?_
  rintro ⟨u, pc⟩ ⟨m2, ⟨hpc, hm, fr, ⟨hb, hv, ht, hn, ha⟩, hi, hj, hx⟩, after⟩
  dsimp only at hpc hm hb hv ht hn ha hi hj hx
  subst pc
  apply lift
  clear lift
  sym => kstep 1; tactic =>
  exact .done _ ⟨m2, ⟨rfl, hm, fr, hb, hv, ht, hn, ha, hi, hj, hx, rfl⟩, after⟩
"""
    proof += "  apply lift\n  clear lift\n"
    if mem:
        key = args[1] if code == "load" else args[0]
        proof += f"""  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := {{ zetaDelta := true }}) [hb, h{key}]
      simp [addr] at hcell
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
"""
    else:
        proof += f"  sym => kstep {n}; tactic =>\n"
    if code == "ret":
        return proof + """  refine .done _ ⟨?_, rfl, fr, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hv, ht]
  exact congrArg UInt64.toBitVec fr.2.1
"""
    if code in ("je", "jne", "js"):
        x, y, _ = args
        test = {"je": f"{reg(x)} = {reg(y)}", "jne": f"{reg(x)} ≠ {reg(y)}",
                "js": f"({reg(x)} - {reg(y)}).msb = true"}[code]
        eq = "==" if code == "je" else "!="
        facts = [f"h{z}" for z in (x, y) if z in registers]
        sign = "\n    exact highBit _" if code == "js" else ""
        proof += f"""  rename_i a
  have branch : (a {eq} 0) = true ↔ {test} := by
    simp (config := {{ zetaDelta := true }}) [{", ".join(facts)}]{sign}
  simp only [branch]
  split
  all_goals exact .done _ ⟨rfl, rfl, fr, hb, hv, ht, hn, ha, hi, hj, hx, hy⟩
"""
        return proof
    dest = args[0] if code in ("load", "mov", "add", "and") else None
    goal = ", ".join("?_" if r == dest else f"h{r}" for r in registers)
    m = "?_" if code == "store" else "rfl"
    proof += f"  refine .done _ ⟨rfl, {m}, fr, {goal}⟩\n"
    if code == "jmp":
        return proof
    facts = [f"h{z}" for z in args if z in registers]
    if code == "mov":
        facts = facts[1:]
    if code == "load":
        facts = ["BitVec.ofInt_ofBytes_toBytes 64 8 rfl"]
    if code == "store":
        facts += ["hb", "addr"]
    return proof + f"  simp (config := {{ zetaDelta := true }}) [{', '.join(facts)}]\n"


def kernel():
    from string import Template
    template = Template(Path(__file__).with_name("KernelArm64.lean.in").read_text())
    text = "".join(sim(index, op) for index, op in enumerate(ops))
    text += """
/-- The complete SCC instruction simulation, including the final return. -/
private theorem verifiedFor (h : ProvidesWithPrivate step edges orig I) :
    Implements (cpuFor step orig) edges program I := by
  apply implements_of_valid
"""
    for index, op in enumerate(ops):
        provider = " h" if op[0] == "edge" else ""
        text += f"  refine checked_cons (check{index} step lift orig edges I{provider}) ?_\n"
    text += "  exact checked_nil\n"
    return template.substitute(edge=lines.index("lasso_edge:"), resume=lines.index("lasso_resume:"),
                               pcs=pcs, proofs=text)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    (out / "Engine.s").write_text("\n".join(lines) + "\n")
    (out / "KernelArm64.lean").write_text(kernel())
