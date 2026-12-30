"""Generate the SysV x86-64 SCC engine and its Kraken proof from Program.txt."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from program import labels, ops, reg

regs = dict(zip("bvtnaijxy", "rdi rsi rdx rcx r8 r9 r10 rax r11".split()))


def arg(x):
    return "%" + regs[x] if x in regs else "$" + x


def label(name):
    # push and pop are reserved in Kraken's AT&T parser.
    return "lasso_" + name if name in {"push", "pop"} else name


def addr(key, disp):
    return f"{disp}(%rdi,{arg(key)},8)"


def lower(op, *args):
    if op in ("add", "and", "mov"):
        d, s = args
        return [f"{op}q {arg(s)}, {arg(d)}"]
    if op == "load":
        d, key, disp = args
        return [f"movq {addr(key, disp)}, {arg(d)}"]
    if op == "store":
        key, disp, s = args
        return [f"movq {arg(s)}, {addr(key, disp)}"]
    if op in ("je", "jne", "js"):
        x, y, target = args
        return [f"cmpq {arg(y)}, {arg(x)}", f"{op} {label(target)}"]
    if op == "jmp":
        return ["jmp " + label(args[0])]
    if op == "edge":
        return ["jmp lasso_edge", "lasso_resume:", "movq $0, %r11"]
    if op == "ret":
        return ["movq %rsi, %rax", "ret"]
    raise ValueError(op)


lines = []
pc = []
for k, instruction in enumerate(ops):
    pc.append(len(lines))
    for name, pos in labels.items():
        if k == pos and name != "lasso_resume":
            lines.append(label(name) + ":")
    lines.extend(lower(*instruction))
lines.append("lasso_edge:")


def proof(k):
    instruction = ops[k]
    op, *args = instruction
    memory = op in ("store", "load")
    additional = " (provider : ProvidesWithPrivate step edges orig I)" if op == "edge" else ""
    steps = f"""-- {' '.join(instruction)}
#guard_msgs (drop info) in
private theorem check{k}{additional} : Sim (cpuFor step orig) edges {k} op{k} I := by
  simp only [op{k}, Sim, cpuFor]
  rintro r m ⟨t, pc⟩ {'w ' if memory else ''}⟨hpc, hm, fr, hb, hv, ht, hn, ha, hi, hj, hx, hy⟩{' ⟨_, mem⟩' if memory else ''}
  dsimp only at hpc hm hb hv ht hn ha hi hj hx hy
  change pc = LaceImage.code.toExecutable.addrOf {pc[k]} at hpc
  subst pc m
"""
    after = {x: 'h' + x for x in regs}
    if op != "edge":
        steps += "  apply lift\n  clear lift\n"
    if memory:
        steps += """  sym =>
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hb, hv, ht, hy, scaled]
    simp [addr] at mem
    exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
"""
    elif op in ("je", "jne", "js"):
        x, y, target = args
        check = {"je": "(u == BitVec.zero 64) = true", "jne": "(!(u == BitVec.zero 64)) = true", "js": "u.msb = true"}[op]
        condition = {"je": f"{reg(x)} = {reg(y)}", "jne": f"{reg(x)} ≠ {reg(y)}", "js": f"({reg(x)} - {reg(y)}).msb = true"}[op]
        steps += f"""  sym => kstep 2; tactic =>
  rename_i u _
  have ok : {check} ↔ {condition} := by
    simp (config := {{ zetaDelta := true }}) [hb, hv, ht, hn, ha, hi, hj, hx, hy,
      BitVec.zero, BitVec.sub_eq_iff_eq_add]
  simp only [ok]
  split
  · sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, fr, hb, hv, ht, hn, ha, hi, hj, hx, hy⟩
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, rfl, fr, hb, hv, ht, hn, ha, hi, hj, hx, hy⟩
"""
        return steps
    elif op == "edge":
        steps += """  intro F framed
  refine eventually_trans _ (enter orig ⟨r.b,r.v,r.t,r.n,r.a⟩ r.i r.j r.x r.y t.dmem) _ _ ?_ ?_
  · apply lift
    clear lift
    sym => kstep 1; tactic =>
    exact .done _ ⟨rfl, rfl, fr, ⟨hb, hv, ht, hn, ha⟩, hi, hj, hx, hy⟩
  intro u hu
  refine eventually_trans _ _ _ _ (provider _ _ _ _ _ _ _ hu F framed) ?_
  rintro ⟨u, pc⟩ ⟨m2, ⟨hpc, hm, fr', ⟨hb', hv', ht', hn', ha'⟩, hi', hj', hx'⟩, after⟩
  dsimp only at hpc hm
  subst pc
  apply lift
  clear lift
  sym => kstep 1; tactic =>
  exact .done _ ⟨m2, ⟨rfl, hm, fr', hb', hv', ht', hn', ha', hi', hj', hx', rfl⟩, after⟩
"""
        return steps
    else:
        steps += "  sym => kstep 1; tactic =>\n"
    if op == "ret":
        return steps + "  exact .done _ ⟨rfl, rfl, fr, hv, ht⟩\n"
    if op in ("load", "mov", "and", "add"):
        after[args[0]] = "?_"
    mem_eq = "?_" if op == "store" else "rfl"
    steps += f"  refine .done _ ⟨rfl, {mem_eq}, fr, {', '.join(after.values())}⟩\n"
    if op != "jmp":
        steps += """  simp (config := { zetaDelta := true }) [hb, hv, ht, hn, ha, hi, hj, hx, hy,
    addr, scaled, BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.add_comm, BitVec.and_comm]
"""
    return steps


def kernel():
    template = Path(__file__).with_name("KernelX64.lean.in").read_text()
    proofs = "\n".join(proof(k) for k in range(len(ops)))
    proofs += """
/-- The linked engine implements all abstract instructions. The only model
obligation is the existing packed edge interface. The final state is at ret. -/
private theorem verifiedFor (h : ProvidesWithPrivate step edges orig I) :
    Implements (cpuFor step orig) edges program I := by
  apply implements_of_valid
"""
    for k, op in enumerate(ops):
        extra = " h" if op == ["edge"] else ""
        proofs += f"  refine checked_cons (check{k} step lift orig edges I{extra}) ?_\n"
    proofs += "  exact checked_nil\n"
    return (template.replace("@EDGE@", str(lines.index("lasso_edge:")))
            .replace("@RESUME@", str(lines.index("lasso_resume:")))
            .replace("@RET@", str(lines.index("ret")))
            .replace("@PC@", str(pc))
            .replace("@PROOFS@", proofs))


def main(out):
    out.mkdir(exist_ok=True, parents=True)
    (out / "KernelX64.lean").write_text(kernel())
    (out / "Engine.s").write_text("".join(
        ("" if line.endswith(":") else "  ") + line + "\n" for line in lines))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
