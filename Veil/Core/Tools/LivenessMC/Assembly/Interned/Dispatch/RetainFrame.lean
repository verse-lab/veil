module

public import Driver
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Retain
open GenericLace.Native Std.ExtHashMap

/-- Slot metadata and the two arena heads after a model expansion. The
new expansion starts at the current heads. A live slot can contain stale
data from a previously flushed component. -/
structure Row where
  frame : W
  pass : W
  slot : W
  size : W
  capacity : W
  edges : W
  marks : W
  oldSize : W
  oldEdges : W

namespace Row

def fields (r : Row) (cap n es marksHead edgeHead : W) : Mem 64 → Prop :=
  wordAt (r.frame + 24) r.size ⋆
  (wordAt (r.pass + 88) cap ⋆
  (wordAt (r.frame + 48) r.slot ⋆
  (wordAt (r.slot + 16) n ⋆
  (wordAt (r.frame + 32) r.edges ⋆
  (wordAt (r.slot + 8) es ⋆
  (wordAt (r.frame + 40) r.marks ⋆
  (wordAt (r.pass + 80) marksHead ⋆
  (wordAt (r.pass + 72) edgeHead ⋆ emp))))))))

def before (r : Row) := r.fields r.capacity r.oldSize r.oldEdges r.marks r.edges

def after (r : Row) := r.fields (r.capacity - r.size) r.size r.edges
  (r.marks + (r.size <<< 3)) (r.edges + (r.size <<< 4))

def result (r : Row) := if r.capacity < r.size then r.before else r.after

private theorem read {p x : W} {Q R : Mem 64 → Prop} {m : Mem 64}
    (h : ((wordAt p x ⋆ Q) ⋆ R) m) :
    Cell p x m ∧ (Q ⋆ (wordAt p x ⋆ R)) m ∧
    ∀ {T m'}, (T ⋆ (wordAt p x ⋆ R)) m' → ((wordAt p x ⋆ T) ⋆ R) m' := by
  rw [sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_, ?_⟩
  · rw [sep_comm_l]; exact h
  · intro T m' h'
    rw [sep_assoc, sep_comm_l]
    exact h'

private theorem put {p x : W} {Q R : Mem 64 → Prop} {m : Mem 64}
    (y : W) (h : ((wordAt p x ⋆ Q) ⋆ R) m) :
    Cell p x m ∧ (Q ⋆ (wordAt p y ⋆ R)) (write m p y) ∧
    ∀ {T m'}, (T ⋆ (wordAt p y ⋆ R)) m' → ((wordAt p y ⋆ T) ⋆ R) m' := by
  rw [sep_assoc] at h
  rw [sep_comm_l Q]
  refine ⟨⟨_, h⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ y.toInt, ?_⟩
  intro T m' h'
  rw [sep_assoc, sep_comm_l]
  exact h'

theorem access {r : Row} {R : Mem 64 → Prop} {m : Mem 64} (h : (r.before ⋆ R) m) :
    let m₁ := write m (r.pass + 88) (r.capacity - r.size)
    let m₂ := write m₁ (r.slot + 16) r.size
    let m₃ := write m₂ (r.slot + 8) r.edges
    let m₄ := write m₃ (r.pass + 80) (r.marks + (r.size <<< 3))
    let m₅ := write m₄ (r.pass + 72) (r.edges + (r.size <<< 4))
    Cell (r.frame + 24) r.size m ∧ Cell (r.pass + 88) r.capacity m ∧
    Cell (r.frame + 48) r.slot m₁ ∧ Cell (r.slot + 16) r.oldSize m₁ ∧
    Cell (r.frame + 32) r.edges m₂ ∧ Cell (r.slot + 8) r.oldEdges m₂ ∧
    Cell (r.frame + 40) r.marks m₃ ∧ Cell (r.pass + 80) r.marks m₃ ∧
    Cell (r.pass + 72) r.edges m₄ ∧ (r.after ⋆ R) m₅ := by
  unfold before fields at h
  obtain ⟨a, h, k₁⟩ := read h
  obtain ⟨b, h, k₂⟩ := put (r.capacity - r.size) h
  obtain ⟨c, h, k₃⟩ := read h
  obtain ⟨d, h, k₄⟩ := put r.size h
  obtain ⟨e, h, k₅⟩ := read h
  obtain ⟨f, h, k₆⟩ := put r.edges h
  obtain ⟨g, h, k₇⟩ := read h
  obtain ⟨i, h, k₈⟩ := put (r.marks + (r.size <<< 3)) h
  obtain ⟨j, h, k₉⟩ := put (r.edges + (r.size <<< 4)) h
  exact ⟨a, b, c, d, e, f, g, i, j, k₁ (k₂ (k₃ (k₄ (k₅ (k₆ (k₇ (k₈ (k₉ h))))))))⟩

theorem sign {x y : W} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y).msb = true ↔ x < y := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.lt_def]
  omega

theorem shifted {x y : W} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y) >>> 63 ≠ 0 ↔ x < y := by
  rw [← sign hx hy]
  simp [← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]

end Row
end GenericLasso.Interned.Retain
