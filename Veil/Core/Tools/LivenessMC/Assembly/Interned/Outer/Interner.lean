module

public import OuterFair
public import OuterPool
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Lasso.InternNat.Correct

/-! A sequence of interner calls, including duplicates. The domain
describes the address range for keys. No rows of the model are stored
there in advance. Each call extends the table that the next call sees. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open GenericLace.Native Lasso Lasso.InternNat

namespace Pool
variable {σ : Type v} [BEq σ] [Hashable σ] (p : Pool σ)

abbrev Call (σ : Type v) [BEq σ] [Hashable σ] :=
  IdTable σ → σ → Nat → IdTable σ → Prop

inductive Fold {α : Type u} {β : Type w} (call : Call σ)
    (key : α → σ) (push : β → α → Nat → β) :
    List α → β → IdTable σ → β → IdTable σ → Prop where
  | done {acc t} : Fold call key push [] acc t acc t
  | more {item rest acc t i next out final}
      (one : call t (key item) i next)
      (tail : Fold call key push rest (push acc item i) next out final) :
      Fold call key push (item :: rest) acc t out final

variable (call : Call σ)

def Correct : Prop :=
  ∀ t s, p.Resident t → s ∈ p.domain →
    p.Resident (t.intern s).2 ∧ call t s (t.intern s).1 (t.intern s).2

variable {p call}

theorem Correct.fold {α : Type u} {β : Type w} (ok : p.Correct call)
    (key : α → σ) (push : β → α → Nat → β) (xs : List α)
    (covered : ∀ x ∈ xs, key x ∈ p.domain) (acc : β) (t : IdTable σ) (init : p.Resident t) :
    let result := xs.foldl (fun (b, t) x =>
      let (i,t) := t.intern (key x)
      (push b x i, t)) (acc, t)
    p.Resident result.2 ∧ Fold call key push xs acc t result.1 result.2 := by
  induction xs generalizing acc t with
  | nil => exact ⟨init,.done⟩
  | cons x xs ih =>
    obtain ⟨resident,one⟩ := ok t (key x) init (covered x List.mem_cons_self)
    obtain ⟨post,tail⟩ := ih (fun y hy => covered y (List.mem_cons_of_mem _ hy))
      (push acc x (t.intern (key x)).1) _ resident
    exact ⟨post,.more one tail⟩

variable [LawfulBEq σ] [LawfulHashable σ]

theorem Correct.seed (ok : p.Correct call) (initial : List σ) (covered : initial ⊆ p.domain) :
    let result := Outer.seed initial
    p.Resident result.2 ∧ (∀ i ∈ result.1, i < result.2.states.size) ∧
    Fold call id (fun ids _ i => ids.push i) initial #[] IdTable.empty result.1 result.2 := by
  have empty : p.Resident IdTable.empty := p.empty
  obtain ⟨post,fold⟩ := ok.fold id (fun (ids : Array Nat) _ i => ids.push i) initial
    (fun _ h => covered h) #[] _ empty
  exact ⟨post, (foldl_internInit initial #[] _ empty.1 (by simp)).2.2.2.1, fold⟩

theorem Correct.step (ok : p.Correct call) (sys : LSys.StepFn Nat σ)
    (t : IdTable σ) (init : p.Resident t) (i : Nat) (hi : i < t.states.size)
    (covered : ∀ edge ∈ (sys t.states[i]).1, edge.2 ∈ p.domain) :
    let row := sys t.states[i]
    let result := (internSys sys).step t i
    p.Resident result.2 ∧ t.Extends result.2 ∧ result.2.Expanded sys i ∧
    result.1 = (internSys sys).peek result.2 i ∧ result.1.2 = row.2 ∧
    Fold call Prod.snd (fun steps e j => steps.push (e.1, j))
      row.1.toList #[] t result.1.1 result.2 := by
  have post := step_spec sys t init.1 i hi
  obtain ⟨ready,fold⟩ := ok.fold Prod.snd
    (fun (steps : Array (LStep Nat Nat)) e j => steps.push (e.1, j))
    (sys t.states[i]).1.toList (fun e h => covered e (by simpa using h)) #[] _ init
  refine ⟨?_, post.2.1, post.2.2.1, post.2.2.2, ?_, ?_⟩ <;>
    simp only [internSys, hi, dite_true, ← Array.foldl_toList]
  · exact ready
  · exact fold

end Pool
end GenericLasso.Interned.Outer
