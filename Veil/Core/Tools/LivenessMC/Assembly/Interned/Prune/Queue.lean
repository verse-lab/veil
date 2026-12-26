module

public import Options
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune
open GenericLace.Native Lasso Std.ExtHashMap

/-- Only the first three words are touched by scheduling. The component
storage follows the header and is shared by all options on the node. -/
def header (p next c w : W) :=
  wordAt p next ⋆ (wordAt (p+8) c ⋆ wordAt (p+16) w)

def link (tail p next c w : W) := wordAt tail p ⋆ header p next c w
def spare (tail p next x y z : W) := wordAt tail next ⋆ header p x y z

def install (tail p next c mask x y z : W) :=
  if eligible c mask = 0 then spare tail p next x y z else link tail p next c (eligible c mask)

def advance (q p next c w : W) :=
  if remaining w = 0 then wordAt q next ⋆ header p next c 0 else link q p next c (remaining w)

variable {tail p next x y z c w : W} {R : Mem 64 → Prop} {m : Mem 64}

private theorem replace {a v : W} (h : (wordAt a v ⋆ R) m) (b : W) :
    (wordAt a b ⋆ R) (write m a b) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

theorem insert (c w : W) (h : (spare tail p next x y z ⋆ R) m) :
    let m₁ := write m p next
    let m₂ := write m₁ (p+8) c
    let m₃ := write m₂ (p+16) w
    Cell tail next m ∧ Cell p x m ∧ Cell (p+8) y m₁ ∧ Cell (p+16) z m₂ ∧ Cell tail next m₃ ∧
      (link tail p next c w ⋆ R) (write m₃ tail p) := by
  simp only [spare, header, link, sep_assoc] at h ⊢
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_, h⟩, ?_⟩
  have h₁ := replace h next
  rw [sep_comm_l _ (wordAt _ y), sep_comm_l _ (wordAt _ y)] at h₁
  refine ⟨⟨_, h₁⟩, ?_⟩
  have h₂ := replace h₁ c
  repeat rw [sep_comm_l _ (wordAt _ z)] at h₂
  refine ⟨⟨_, h₂⟩, ?_⟩
  have h₃ := replace h₂ w
  repeat rw [sep_comm_l _ (wordAt tail next)] at h₃
  refine ⟨⟨_, h₃⟩, ?_⟩
  have done := replace h₃ p
  simpa only [sep_assoc, sep_comm, sep_comm_l] using done

theorem consumeHead (h : (link tail p next c w ⋆ R) m) :
    let m₁ := write m (p+16) (remaining w)
    Cell tail p m ∧ Cell (p+16) w m ∧ Cell (p+8) c m ∧
      (if remaining w = 0 then
        Cell p next m₁ ∧ Cell tail p m₁ ∧
          (advance tail p next c w ⋆ R) (write m₁ tail next)
       else (advance tail p next c w ⋆ R) m₁) := by
  simp only [advance, link, header, sep_assoc] at h ⊢
  refine ⟨⟨_, h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt _ c)] at h
  have hc : Cell (p+8) c m := ⟨_,h⟩
  repeat rw [sep_comm_l _ (wordAt _ w)] at h
  refine ⟨⟨_,h⟩, hc, ?_⟩
  have h₁ := replace h (remaining w)
  repeat rw [sep_comm_l _ (wordAt p next)] at h₁
  split
  · rename_i last
    refine ⟨⟨_,h₁⟩, ?_⟩
    repeat rw [sep_comm_l _ (wordAt tail p)] at h₁
    refine ⟨⟨_, h₁⟩, ?_⟩
    have done := replace h₁ next
    simpa only [last, sep_assoc, sep_comm, sep_comm_l] using done
  · simpa only [sep_assoc, sep_comm, sep_comm_l] using h₁

end GenericLasso.Interned.Prune
