module

public import OuterMap
public import InternTable
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table

/-! Bound the provider by the key space, even for calls that do not
occur in a completed search. Invalid indices return no steps exactly as
in internSys. Changing the predicate between rechecks is unrestricted. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open GenericLace.Native Lasso Lasso.InternNat

structure Pool (σ : Type v) where
  ids : W
  states : W
  key : σ → W
  domain : List σ
  capacity : Nat
  nd : domain.Nodup
  space : domain.length ≤ capacity
  small : capacity < 2 ^ 64

namespace Pool
variable {σ : Type v} [BEq σ] [Hashable σ] (p : Pool σ)

def Resident (t : IdTable σ) : Prop :=
  t.Indexed ∧ t.states.toList ⊆ p.domain ∧ t.states.size ≤ p.capacity

def memory (t : IdTable σ) :=
  tableAt p.ids p.states p.key p.domain p.capacity t

abbrev State := {st : St (IdTable σ) // p.Resident st.table}

def Closed (sys : LSys.StepFn Nat σ) : Prop :=
  ∀ s ∈ p.domain, ∀ e ∈ (sys s).1, e.2 ∈ p.domain

variable [LawfulBEq σ] [LawfulHashable σ]

theorem empty : p.Resident IdTable.empty :=
  ⟨IdTable.indexed_empty, by simp [IdTable.empty], by simp [IdTable.empty]⟩

variable {p} {sys : LSys.StepFn Nat σ}

theorem Resident.intern {t : IdTable σ} {s : σ} (ht : p.Resident t) (h : s ∈ p.domain) :
    p.Resident (t.intern s).2 :=
  ⟨IdTable.intern_indexed t ht.1 s, table_fits ht.1 ht.2.1 h p.space⟩

private theorem resident_fold (edges : List (LStep Nat σ))
    (ok : ∀ e ∈ edges, e.2 ∈ p.domain)
    (acc : Array (LStep Nat Nat)) (t : IdTable σ) (ht : p.Resident t) :
    p.Resident (edges.foldl internStep (acc,t)).2 := by
  induction edges generalizing acc t with
  | nil => exact ht
  | cons e edges ih =>
    rw [List.foldl_cons, internStep]
    exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) _ _ (ht.intern (ok e List.mem_cons_self))

theorem Closed.load (closed : p.Closed sys) (st : p.State) (i : Nat) :
    p.Resident (st.val.load (internSys sys) i).2.table := by
  change p.Resident ((internSys sys).step st.val.table i).2
  by_cases hi : i < st.val.table.states.size
  · have key : st.val.table.states[i] ∈ p.domain :=
      st.property.2.1 (by simp)
    simp only [internSys, hi, dite_true, ← Array.foldl_toList]
    exact resident_fold (sys st.val.table.states[i]).1.toList
      (fun e h => closed _ key e (by simpa using h)) #[] _ st.property
  · simp only [internSys, hi, dite_false]
    exact st.property

def Closed.expand (closed : p.Closed sys) (a : TGBA Nat) (cs : Spec)
    (st : p.State) (q : Vertex) : Expansion Vertex × p.State :=
  let r := InternNat.expand (internSys sys) a cs st.val q
  (r.1, ⟨r.2, by exact closed.load st q.1⟩)

def Closed.kept (closed : p.Closed sys) (a : TGBA Nat) (cs : Spec) :
    Prune.ExpansionFn Vertex (Std.HashSet Nat) p.State := fun st keep q =>
  let r := keptExpand (internSys sys) a cs st.val keep q
  (r.1, ⟨r.2, by exact closed.load st q.1⟩)

/-- The invariant can be erased from both the intermediate table and
the final table, even when the accepting witness is from a recheck. -/
theorem Closed.executes (closed : p.Closed sys) (a : TGBA Nat) (ds : Fair) (roots : List Nat)
    {m : p.State} {r : Result Vertex p.State}
    (run : Search (compile a ds) (closed.expand a (compile a ds)) (closed.kept a (compile a ds))
      (TGBAProduct.initialStates a roots) m r) :
    Executes (internSys sys) a ds roots m.val (r.map Subtype.val) :=
  Search.executes (internSys sys) a ds roots Subtype.val (fun _ _ => rfl) (fun _ _ _ => rfl) run

end Pool
end GenericLasso.Interned.Outer
