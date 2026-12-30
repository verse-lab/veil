"""Emit assembly and Kraken proofs for the Paxos and Raft word operations."""

# Each routine names an independent Lean specification, its ABI arguments
# and a tree of (comparison, taken, fall-through) branches. The two symbolic
# results are the unchanged packet count k and the incremented next request.
PROGRAMS = {
    "raft_request_vote": (
        "RaftTimeout.requestVote", "role count",
        ("role = 1", ("count = 0", 1, 2), 0),
    ),
    "raft_conflict": (
        "RaftTimeout.conflict", "ri rj ti tj decrease",
        ("decrease = 1", 1, ("ri = 2", ("rj = 2", ("ti = tj", 1, 0), 0), 0)),
    ),
    "raft_client": (
        "RaftTimeout.client", "role next limit",
        ("role = 2", ("next < limit", "next", 0), 0),
    ),
    "paxos_respond": (
        "PaxosResponder.enabled", "stage tag ballot maximum",
        ("stage = 1",
         ("tag = 1", ("maximum < ballot", 1, 0), 0),
         ("stage = 2", ("tag = 2", ("ballot < maximum", 0, 1), 0), 0)),
    ),
    "raft_network": (
        "RaftTimeout.network", "duplicate k",
        ("duplicate = 1", ("k = 1", 3, 0), "k"),
    ),
    "paxos_propose": (
        "PaxosPropose.accept", "covered greatest matched b",
        ("covered = 0", 0,
         ("greatest = 0", 1, ("greatest < b", ("matched = 0", 0, 1), 0))),
    ),
    "raft_leader": (
        "RaftTimeout.becomeLeader", "role granted servers",
        ("role = 1", ("half < granted", 2, 0), 0),
    ),
    "paxos_check": (
        "PaxosChecks.safe", "leftChosen rightChosen voted promised",
        ("promised < voted", 0, ("leftChosen = 0", 1, ("rightChosen = 0", 1, 0))),
    ),
}

IMPORTS = [
    "PaxosChecks", "PaxosPropose", "NetworkWord", "RaftElectionWord",
    "InvariantWord", "ClientWord", "PaxosResponder",
]

ARG_REGS = {
    "X64": ("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
    "Arm64": tuple(f"X{i}" for i in range(8)),
}

# Kraken leaves the x86 auxiliary flag unspecified after a shift.
SHIFT_ONE = """sym => kstep 1; tactic =>
rename_i amount
have shift : amount = 1 := rfl
simp only [shift, show 1 < 64 by decide, show ((1 : Nat) == 0) = false by decide,
  show ((1 : Nat) == 1) = true by decide, Bool.false_eq_true, ite_true, ite_false]
intro af"""

NORMALIZE_HALF = """  have norm : BitVec.ofNat 64 ((servers.toNat >>> 1) % 2^64) = servers >>> 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show servers.toNat >>> 1 < 2^64 from
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) servers.isLt)]
  erw [norm]"""


def module(name: str) -> str:
    """Return the Lean namespace used to bind this symbol to the ELF."""
    return name.title().replace("_", "") + "Image"


class Routine:
    """Collect leaf lemmas and comparison bounds while lowering a decision tree."""

    def __init__(self, arch, name):
        self.arch = arch
        self.x86 = arch == "X64"
        self.name = name
        self.spec, self.params, self.tree = PROGRAMS[name]
        self.regs = dict(zip(self.params.split(), ARG_REGS[arch]))
        self.cases = []
        self.bounded = set()

    def operand(self, arg):
        if arg == "half":
            arg = "servers"
        if arg not in self.regs:
            return ("$" if self.x86 else "#") + str(arg)
        reg = self.regs[arg]
        return "%" + reg if self.x86 else reg.lower()

    def leaf(self, result, path):
        """Prove the return value from the comparisons along this path."""
        arg = self.operand(result)
        steps = ["sym => kstep; tactic =>", "returnWord" if self.x86 else "returnWord hlr"]
        asm = [f"  movq {arg}, %rax" if self.x86 else f"  mov x0, {arg}"]
        value = str(result)
        if isinstance(result, int):
            steps.append(f"change {value} = _")
        else:
            facts = "h" + result
            if result == "next":
                value += " + 1"
                if self.x86:
                    asm.append("  addq $1, %rax")
                    facts += ", BitVec.add_comm"
                else:
                    asm = [f"  add x0, {arg}, #1"]
            steps.append(f"simp (config := {{ zetaDelta := true }}) [{facts}]")

        lemma = f"leaf{len(self.cases)}"
        ctx = " ".join(f"(_h{i} : {p})" for i, p in enumerate(path))
        args = " ".join(f"b{i}" for i in range(len(path)))
        self.cases.append(
            f"private theorem {lemma} ({self.params} : W) {ctx} :\n"
            f"    {value} = {self.spec} {self.params} := by\n"
            f"  unfold {self.spec}\n  grind\n"
        )
        steps.append(f"exact {lemma} {self.params} {args}")
        return asm + ["  ret"], steps

    def compare(self, a, op, b, target):
        """Emit the comparison and its Kraken branch condition."""
        left, right = self.operand(a), self.operand(b)
        if self.x86:
            jump = "js" if op == "<" else "jz"
            flag = "u.msb = true" if op == "<" else "(u == BitVec.zero 64) = true"
            return [f"  cmpq {right}, {left}", f"  {jump} {target}"], flag
        if op == "<":
            return [
                f"  sub x9, {left}, {right}",
                "  orr x9, xzr, x9, lsr #63",
                f"  cbnz x9, {target}",
            ], "(u != 0) = true"
        if b == "0":
            return [f"  cbz {left}, {target}"], "(u == 0) = true"
        return [f"  eor x9, {left}, {right}", f"  cbz x9, {target}"], "(u == 0) = true"

    def branch(self, condition, target):
        """Relate a hardware branch to the corresponding Lean proposition."""
        a, op, b = condition.split()
        asm, flag = self.compare(a, op, b, target)
        count = len(asm)
        facts = ["h" + arg for arg in (a, b) if arg in self.regs]
        steps = []
        if a == "half":
            # Raft's quorum test compares floor(server count / 2) with votes.
            condition = "(servers >>> 1) < granted"
            facts.append("hservers")
            if self.x86:
                asm.insert(0, "  shrq $1, %rdx")
                steps.extend(SHIFT_ONE.splitlines())
            else:
                asm.insert(0, "  orr x2, xzr, x2, lsr #1")
                count += 1
        if self.x86 and op == "=":
            facts.append("BitVec.zero")
            if b != "0":
                facts.append("BitVec.sub_eq_iff_eq_add")
        steps.extend([
            f"sym => kstep {count}; tactic =>",
            "rename_i u _" if self.x86 else "rename_i u",
            f"have condition : {flag} ↔ {condition} := by",
            f"  simp (config := {{ zetaDelta := true }}) [{', '.join(facts)}]",
        ])
        if op == "<":
            # Testing the sign of a subtraction requires both operands to fit.
            self.bounded.update(("servers" if a == "half" else a, b))
            lemma = "compareWords" if self.x86 else "shiftedCompare"
            if a == "half":
                if self.x86:
                    steps.extend(NORMALIZE_HALF.splitlines())
                steps.extend([
                    "  have small : (servers >>> 1).toNat < 2^63 := by",
                    "    simp [Nat.shiftRight_eq_div_pow]; omega",
                    f"  exact {lemma} (servers >>> 1) granted small fitgranted",
                ])
            else:
                steps.append(f"  exact {lemma} {a} {b} fit{a} fit{b}")
        return condition, asm, steps + ["simp only [condition]", "split"]

    def walk(self, node, path):
        if not isinstance(node, tuple):
            return self.leaf(node, path)
        condition, taken, fallthrough = node
        depth = len(path)
        target = f"{self.name}_yes{len(self.cases)}_{depth}"
        prop, asm, steps = self.branch(condition, target)
        # Assembly lays out the fall-through first. Lean's split starts with true.
        no, no_steps = self.walk(fallthrough, path + [f"¬ ({prop})"])
        yes, yes_steps = self.walk(taken, path + [prop])
        asm.extend([*no, target + ":", *yes])
        steps.append(f"· rename_i b{depth}")
        steps.extend("  " + step for step in yes_steps)
        steps.extend([f"rename_i b{depth}", *no_steps])
        return asm, steps

    def theorem(self, steps):
        """State the ABI contract for the complete linked function."""
        mod = module(self.name)
        abi = "SysV" if self.x86 else "AAPCS64"
        flags = "hdf" if self.x86 else "hlr"
        intro = ", ".join("h" + arg for arg in self.regs)
        argspec = " ∧ ".join(f"t.regs.{r}.toBitVec = {a}" for a, r in self.regs.items())
        bounds = "".join(f" (fit{a} : {a}.toNat < 2^63)" for a in self.regs if a in self.bounded)
        cases = "\n".join(self.cases)
        proof = "\n".join("  " + step for step in steps)
        return f"""
namespace {mod}
open _root_.{mod}
{cases}
theorem correct ({self.params} : W){bounds} :
    letI := layout
    GenericLace.Native.{self.arch}.encoding code = some bytes ∧
    ∀ (R : Mem 64 → Prop) (ra : Int64),
      CallSpec code "{self.name}" ra
        (fun t => {abi}.Call 0 R ra t ∧ {argspec})
        (fun t s => {abi}.Ret 0 R ra t s ∧ RetU64 s ({self.spec} {self.params})) (by decide) := by
  letI := layout
  refine ⟨encoded, ?_⟩
  intro R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, {flags}, hmem⟩, {intro}⟩
{proof}

end {mod}
"""


def emit(arch: str, name: str) -> tuple[str, str]:
    """Return the function assembly and the Lean proof of its call contract."""
    routine = Routine(arch, name)
    body, steps = routine.walk(routine.tree, [])
    return "\n".join([name + ":", *body]) + "\n", routine.theorem(steps)
