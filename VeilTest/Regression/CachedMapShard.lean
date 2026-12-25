module

public import Veil
public import Veil.Util.CachedMapShard
public meta import Veil.Util.CachedMapShard

/-!
Compare the default tree and the cached map on the same parallel search.
Every worker rediscovers the first layer through `choose` and proposes 65
through `finish`. Only the picks 64 then 1 reach 66. Recovering that trace
checks the log entries for both layers after the duplicate states were merged.
-/

veil module CachedShardSearch

param limit : Nat
individual x : Nat

#gen_state

after_init { x := 0 }

action choose {
  let k ← pick (Fin 65)
  x := k.val
}

action finish {
  require x ≠ 0
  let d ← pick (Fin 2)
  x := if x = 64 ∧ d.val = 1 then 66 else 65
}

invariant [bounded] x ≤ limit

#gen_spec

/-- info: ✅ No violation (explored 67 states) -/
#guard_msgs in
#model_check interpreted { limit := 66 } {}
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/-- info: ✅ No violation (explored 67 states) -/
#guard_msgs in
#model_check interpreted { limit := 66 } {} (seenSet := HashMapShard)
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/-- info: ✅ No violation (explored 67 states) -/
#guard_msgs in
#model_check interpreted { limit := 66 } {} (seenSet := CachedMapShard)
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/-- info: ✅ No violation (explored 67 states) -/
#guard_msgs in
#model_check interpreted { limit := 66 } {} (seenSet := CachedMapShard) (fingerprintType := UInt64)
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/--
error: ❌ Violation: safety_failure (violates: bounded)
  State 0 (via init):
    x = 0
  State 1 (via choose):
    choices: k = 64
    x = 64
  State 2 (via finish):
    choices: d = 1
    x = 66
-/
#guard_msgs in
#model_check interpreted { limit := 65 } {}
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/--
error: ❌ Violation: safety_failure (violates: bounded)
  State 0 (via init):
    x = 0
  State 1 (via choose):
    choices: k = 64
    x = 64
  State 2 (via finish):
    choices: d = 1
    x = 66
-/
#guard_msgs in
#model_check interpreted { limit := 65 } {} (seenSet := CachedMapShard)
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

/--
error: ❌ Violation: safety_failure (violates: bounded)
  State 0 (via init):
    x = 0
  State 1 (via choose):
    choices: k = 64
    x = 64
  State 2 (via finish):
    choices: d = 1
    x = 66
-/
#guard_msgs in
#model_check interpreted { limit := 65 } {} (seenSet := HashMapShard)
  (parallelCfg := some { numSubTasks := 3, thresholdToParallel := 1 })

end CachedShardSearch

-- Exercise cache activation, slot replacement, old versions, misses and log updates.
-- These three Nat fingerprints have the same cache slot.
private def checkCache : Bool := Id.run do
  let mut s : CachedMapShard Nat Nat := KeyShard.empty Nat
  for i in [:1025] do
    s := MapShard.insert s i i
  let a := 1024
  let b := 47392
  let c := 122417
  let slot := CachedMapShard.index (hash a)
  if slot != CachedMapShard.index (hash b) || slot != CachedMapShard.index (hash c) then
    return false
  let t := MapShard.insert s b 42
  let u := MapShard.insert t a 99
  return s.keys[slot]? == some a && t.keys[slot]? == some b && u.keys[slot]? == some a &&
    !KeyShard.contains s b && KeyShard.contains t a && KeyShard.contains t b &&
    !KeyShard.contains t c && KeyShard.contains u b && MapShard.get? t a == some a &&
    MapShard.get? u a == some 99 && MapShard.get? u b == some 42 &&
    KeyShard.size (α := Nat) u == 1026

#guard checkCache
