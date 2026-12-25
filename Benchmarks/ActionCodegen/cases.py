"""Existing Veil modules and closed instantiations used as test inputs."""

CASES = {
    "simple": ("Examples.LivenessMC.CAVA_BoolProgs.Simple", "BoolProgSimple",
               "BoolProgSimple.enumerableTransitionSystem {}"),
    "philosophers": ("Examples.LivenessMC.CAVA_BoolProgs.Philosophers", "BoolProgPhilosophers",
                     "BoolProgPhilosophers.enumerableTransitionSystem {}"),
    "commit": ("Examples.TLA.TwoPhaseCommit", "TwoPhaseCommit",
               "TwoPhaseCommit.enumerableTransitionSystem (Fin 3) RMStateType_IndT TMStateType_IndT {}"),
    "token": ("Examples.TLA.EWD840", "EWD840", "EWD840.enumerableTransitionSystem 5 Color_IndT {}"),
}
