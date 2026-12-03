# Multi-file model reproducers

Run these commands independently from the repository root. Each checks behavior that should succeed. The entry points live outside the default suite while these failures are open. Their imported declaration files build as part of `VeilTest`.

| Command | What it checks | Current failure |
| --- | --- | --- |
| `lake lean scripts/tests/multifile-model/CheckProperty.lean` | `chosen` uses the scoped instance that the property file proves selects `true`. | The model checker reports a liveness violation. |
| `lake lean scripts/tests/multifile-model/ShadowJoin.lean` | A sibling's `Counter.usable` leaves the original implication between identical predicates provable and valid in the model. | The model checker reports a violation and the proof by assumption fails. |
| `lake lean scripts/tests/multifile-model/NotationJoin.lean` | Assembly accepts scoped notation opened above the original `veil module` command. | The notation has no elaborator and the diagnostic points into `NotationJoin.lean`. |

For assertion IDs, use the model checker's JSON encoder and a JavaScript consumer together.

```sh
lake lean scripts/tests/multifile-model/WireIds.lean | node scripts/tests/multifile-model/check-ids.mjs
```

Lean checks that the two assertion sites have distinct IDs. Node parses the resulting JSON, compares the IDs, and reports that they remain distinct. IDs outside the JavaScript safe integer range travel as decimal strings.
