module

public import Fifo
public import Arena
public import Kraken.OmniSemantics

@[expose] public section

namespace GenericLace.Native

structure V where
  fuel : W
  head : W
  base : W
  tail : W
  count : W

def V.prepend (v : V) : V := { v with head := v.head - 8, count := v.count + 1 }
def V.pop (v : V) : V := { v with head := v.head + 8, fuel := v.fuel - 1 }
def V.push (v : V) : V := { v with tail := v.tail + 8, count := v.count + 1 }

abbrev Cell (p x : W) (m : Mem 64) : Prop := ∃ F, (wordAt p x ⋆ F) m
abbrev mark (m : Mem 64) (base k value : W) := m.storeInt (base+k) 8 value.toInt
abbrev write (m : Mem 64) (p k : W) := m.storeInt p 8 k.toInt

structure Driver (S : Type) where
  step : S → (S → Prop) → Prop
  entry : W → W → W → W → W → Mem 64 → S → Prop
  seed : V → W → W → Mem 64 → S → Prop
  loop : V → Mem 64 → S → Prop
  ask : V → W → W → Mem 64 → S → Prop
  accept : V → W → W → W → Mem 64 → S → Prop
  exit : W → W → Mem 64 → S → Prop

variable {S : Type}

structure Blocks (d : Driver S) : Prop where
  init : ∀ {s f h b p n m}, d.entry f h b p n m s →
    Eventually d.step (d.seed ⟨f, h, b, h, 2⟩ p n m) s
  seedDone : ∀ {s v p m}, d.seed v p 0 m s → Eventually d.step (d.loop v m) s
  seedDuplicate : ∀ {s v p n k m y}, d.seed v p n m s → n ≠ 0 → Cell p k m →
    Cell (v.base + k) y m → y ≠ 0 → Eventually d.step (d.seed v (p + 8) (n - 1) m) s
  seedFresh : ∀ {s v p n k m}, d.seed v p n m s → n ≠ 0 → Cell p k m →
    Cell (v.base + k) 0 m → Cell (v.head - 8) 0 (mark m v.base k n) →
    Eventually d.step (d.seed v.prepend (p + 8) (n - 1)
      (write (mark m v.base k n) (v.head - 8) k)) s
  exhausted : ∀ {s v m}, d.loop v m s → v.fuel = 0 →
    Eventually d.step (d.exit 0 0 m) s
  empty : ∀ {s v m}, d.loop v m s → v.fuel ≠ 0 → v.head = v.tail →
    Eventually d.step (d.exit v.count 0 m) s
  pop : ∀ {s v m k}, d.loop v m s → v.fuel ≠ 0 → v.head ≠ v.tail → Cell v.head k m →
    Eventually d.step (d.ask v.pop k 0 m) s
  finish : ∀ {s v k i m}, d.accept v k i 0 m s → Eventually d.step (d.loop v m) s
  fail : ∀ {s v k i m}, d.accept v k i 1 m s → Eventually d.step (d.exit 1 k m) s
  duplicate : ∀ {s v k i x m y}, d.accept v k i x m s → x ≠ 0 → x ≠ 1 →
    Cell (v.base + x) y m → y ≠ 0 → Eventually d.step (d.ask v k (i+1) m) s
  fresh : ∀ {s v k i x m}, d.accept v k i x m s → x ≠ 0 → x ≠ 1 →
    Cell (v.base + x) 0 m → Cell v.tail 0 (mark m v.base x (stepWord k i)) →
    Eventually d.step (d.ask v.push k (i+1) (write (mark m v.base x (stepWord k i)) v.tail x)) s

end GenericLace.Native
