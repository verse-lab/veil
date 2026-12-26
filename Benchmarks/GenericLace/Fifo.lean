module

@[expose] public section

namespace GenericLace.Native

abbrev W := BitVec 64
abbrev Rows := W → Option (List W)

structure Fifo where
  seen : List W
  queue : List W

def Fifo.add (s : Fifo) (k : W) : Fifo :=
  if k ∈ s.seen then s else ⟨k :: s.seen, s.queue ++ [k]⟩

/-- Sequential Lace prepends each first representative during initialization.
Successors discovered during the search are instead appended by 'add'. -/
def Fifo.seed (s : Fifo) (k : W) : Fifo :=
  if k ∈ s.seen then s else ⟨k :: s.seen, k :: s.queue⟩

def start (roots : List W) : Fifo := roots.foldl Fifo.seed ⟨[], []⟩

/-- Zero means out of fuel, one signals a violation, and two
plus the number of discoveries records a completed safe search. -/
def search (rows : Rows) : Nat → Fifo → Nat
  | 0, _ => 0
  | _ + 1, ⟨seen, []⟩ => seen.length + 2
  | fuel + 1, ⟨seen, key :: rest⟩ =>
    match rows key with
    | none => 1
    | some children => search rows fuel (children.foldl Fifo.add ⟨seen, rest⟩)

abbrev Marks := W → W
def blank : Marks := fun _ => 0
def put (log : Marks) (key value : W) : Marks :=
  fun x => if x = key then value else log x

/-- The upper 40 bits are the parent key, the low 24 the success index.
A zero parent identifies an initial discovery, counted from the end of
the input so the seeding loop need only store its remaining length. -/
def stepWord (k i : W) : W := (k <<< 24) + i

structure Output where
  code : Nat
  bad : W
  marks : Marks

def seedLog : List W → Fifo → Marks → Marks
  | [], _, log => log
  | x :: xs, st, log =>
    seedLog xs (st.seed x)
      (if x ∈ st.seen then log else put log x (.ofNat 64 (x :: xs).length))

def rowLog (k : W) : List W → Nat → Fifo → Marks → Marks
  | [], _, _, log => log
  | x :: xs, i, st, log =>
    rowLog k xs (i+1) (st.add x)
      (if x ∈ st.seen then log else put log x (stepWord k (.ofNat 64 i)))

def runLog (rows : Rows) : Nat → Fifo → Marks → Output
  | 0, _, log => ⟨0, 0, log⟩
  | _ + 1, ⟨seen, []⟩, log => ⟨seen.length + 2, 0, log⟩
  | fuel + 1, ⟨seen, key :: rest⟩, log =>
    match rows key with
    | none => ⟨1, key, log⟩
    | some xs => runLog rows fuel (xs.foldl Fifo.add ⟨seen, rest⟩)
        (rowLog key xs 0 ⟨seen, rest⟩ log)

def logged (rows : Rows) (fuel : Nat) (roots : List W) : Output :=
  runLog rows fuel (start roots) (seedLog roots ⟨[], []⟩ blank)

theorem runLog_code (rows : Rows) (fuel : Nat) (st : Fifo) (log : Marks) :
    (runLog rows fuel st log).code = search rows fuel st := by
  induction fuel generalizing st log with
  | zero => rfl
  | succ n ih =>
    rcases st with ⟨seen, _ | ⟨k, q⟩⟩
    · rfl
    · rw [runLog, search]
      split
      · rfl
      · exact ih _ _

theorem logged_code (rows : Rows) (fuel : Nat) (roots : List W) :
    (logged rows fuel roots).code = search rows fuel (start roots) :=
  runLog_code ..

theorem stepWord_value {k i : W} (hk : k.toNat < 2^40) (hi : i.toNat < 2^24) :
    (stepWord k i).toNat = k.toNat * 2^24 + i.toNat := by
  simp only [stepWord, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem stepWord_ne_zero {k i : W} (nz : k ≠ 0) (hk : k.toNat < 2^40) (hi : i.toNat < 2^24) :
    stepWord k i ≠ 0 := by
  intro eq
  have v := stepWord_value hk hi
  rw [eq] at v
  apply nz
  apply BitVec.toNat_inj.mp
  change 0 = _ at v
  change k.toNat = 0
  omega

end GenericLace.Native
