import LaceSpec
import Examples.LivenessMC.CAVA_BoolProgs.Simple
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.EWD840

-- The same command handles closed and parameterized models.
#lace_spec simple := BoolProgSimple {} {}
#lace_spec commit := TwoPhaseCommit { RM := Fin 3 } {}
#lace_spec token := EWD840 { n := 5 } {}

-- The final empty-queue call consumes one unit of fuel.
#guard ActionCodegen.Search.verdict (simple.check 16) == 0
#guard ActionCodegen.Search.verdict (simple.check 17) == 1
#guard commit.params.invariants.length > 0
#guard token.params.invariants.length > 0
