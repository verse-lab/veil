# Multi-file model reproducers

The temporal regressions run with `lake build VeilTest`. To run them individually, use the following targets from the repository root.

| Target for `lake build` | What it checks |
| --- | --- |
| `VeilTest.Regression.ActionFiles.Review.CheckProperty` | State and theory predicates and a supplied action argument use the scoped instance from the declaring file. A sibling supplies an action used in the formula and introduces conflicting names and instances. |
| `VeilTest.Regression.ActionFiles.Review.ShadowJoin` | A sibling's `Counter.usable` leaves the original implication provable and valid in the model. |
| `VeilTest.Regression.ActionFiles.Review.TypedJoin` | Imported predicates preserve modular arithmetic, dependent domains, pattern matching, and check-time enumeration. |
| `VeilTest.Regression.ActionFiles.Review.NotationJoin` | The property retains scoped notation in a predicate and a quantified domain. |

The scoped-instance target exercises inferred and explicit temporal binder domains, including a proof. Its declaration file also checks that ambiguous binders produce a diagnostic before assembly.

For assertion IDs, use the model checker's JSON encoder and a JavaScript consumer together.

```sh
lake lean scripts/tests/multifile-model/WireIds.lean | node scripts/tests/multifile-model/check-ids.mjs
```

Lean checks that the two assertion sites have distinct IDs. Node parses the resulting JSON, compares the IDs, and reports that they remain distinct. IDs outside the JavaScript safe integer range travel as decimal strings.
