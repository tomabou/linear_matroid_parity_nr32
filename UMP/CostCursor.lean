import UMP.TaggedClimb

/-!
# Elementary costs for the persistent three-cursor comparison

Rows are direct indices into materialized scalar columns, a live-bit array,
a class array, and a scratch bit array. A list is traversed with a cursor.
A tail or a column is passed by reference. Visits are proof annotations.
Each loop charges its final test, tests and advances at each iteration,
and all single-slot operations. No elimination or activity-mask maintenance
is included here. These supply the tables for a comparison.

A failed child does two single-slot writes. Full class materialization
happens just once, on exit. Both that pass and scratch initialization
run over the actual order, which must cover every row.
-/

namespace UMP.Root.UnitStep.Stack.ScanCost
open UMP.Profile Cursor

variable {F R S T J : Type} [Field F] [DecidableEq F] [DecidableEq R]

/-- Each leaf inspects a bounded number of scalar entries. -/
inductive Test (F R : Type)
  | incident (c d : R → F)
  | cross (c d : R → F) (a : R)
  | different (C : R → R) (M : R → Bool) (ρ a : R)
  | both (p q : Test F R)

/-- One class and one mark read followed by one conditional select. -/
def color (C : R → R) (M : R → Bool) (ρ i : R) : R × ℕ :=
  let j := C i
  (if M j then ρ else j, 1+1+1)

/-- The first leaf has two scalar reads, two zero tests and one Boolean
operation. The second has four reads, two products, subtraction and a
zero test. The third compares two scalar indices. -/
def Test.run : Test F R → R → Bool × ℕ
  | .incident c d, i => (decide (c i ≠ 0 ∨ d i ≠ 0), 2+2+1)
  | .cross c d a, i => (decide (c a * d i - c i * d a ≠ 0), 4+2+1+1)
  | .different C M ρ a, i =>
      let x := color C M ρ i
      let y := color C M ρ a
      (decide (x.1 ≠ y.1), x.2 + y.2 + 1)
  | .both p q, i =>
      let x := p.run i
      let y := q.run i
      (x.1 && y.1, x.2 + y.2 + 1)

/-- Each row pays for a loop test, a row read and a decision. A miss also
advances the cursor. A hit returns the current suffix unchanged. -/
def scan (p : Test F R) : List R → Position R × ℕ
  | [] => (⟨[],0⟩,1)
  | i :: xs =>
      let h := p.run i
      if h.1 then (⟨i::xs,1⟩, 1+1+h.2+1)
      else
        let t := scan p xs
        (⟨t.1.rest,t.1.visits+1⟩, 1+1+h.2+1+1+t.2)

theorem scan_spec (p : Test F R) (f : R → Bool)
    (h : ∀ i, (p.run i).1 = f i ∧ (p.run i).2 ≤ 13) (xs : List R) :
    (scan p xs).1 = seek f xs ∧ (scan p xs).2 ≤ 17 * (seek f xs).visits + 1 := by
  induction xs with
  | nil => simp [scan,seek]
  | cons i xs ih =>
    obtain ⟨eq,le⟩ := h i
    cases e : f i <;> simp only [scan,eq,e,seek,Bool.false_eq_true,↓reduceIte,ih.1,true_and]
    all_goals have := ih.2; omega

/-- A filter pass. Each row uses a test, row read, live read, branch and
cursor advance. Appending a retained ID uses one write and one increment. -/
def activeRows (live : R → Bool) : List R → List R × ℕ
  | [] => ([],1)
  | i :: xs =>
      let h := live i
      let t := activeRows live xs
      if h then (i :: t.1, 1+1+1+1+1+1+1+t.2) else (t.1, 1+1+1+1+1+t.2)

omit [DecidableEq R] in
theorem activeRows_spec (live : R → Bool) (xs : List R) :
    (activeRows live xs).1 = xs.filter live ∧ (activeRows live xs).2 ≤ 7*xs.length+1 := by
  induction xs with
  | nil => simp [activeRows]
  | cons i xs ih =>
    have := ih.2
    cases e : live i <;> simp [activeRows,e,ih.1] <;> omega

/-- Overwrite scratch in a complete pass. The old contents are immaterial.
Test, row read, comparison, write and advance. -/
def clear (old : R → Bool) (u : R) : List R → (R → Bool) × ℕ
  | [] => (old,1)
  | i :: xs =>
      let t := clear old u xs
      (Function.update t.1 i (decide (i = u)), 1+1+1+1+1+t.2)

/-- Materialize class IDs on exit. Test, row read, lookup, write, advance.
The input C remains fixed until the pass finishes. -/
def flush (C : R → R) (M : R → Bool) (ρ : R) : List R → (R → R) × ℕ
  | [] => (C,1)
  | i :: xs =>
      let t := flush C M ρ xs
      let z := color C M ρ i
      (Function.update t.1 i z.1, 1+1+z.2+1+1+t.2)

theorem clear_spec (old : R → Bool) (u : R) (xs : List R) (all : ∀ i, i ∈ xs) :
    (clear old u xs).1 = (fun i => decide (i = u)) ∧ (clear old u xs).2 = 5*xs.length+1 := by
  constructor
  · funext i
    specialize all i
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      by_cases e : i = j
      · simp [clear,e]
      · simp [clear,e,ih ((List.mem_cons.mp all).resolve_left e)]
  · clear all
    induction xs with
    | nil => simp [clear]
    | cons i xs ih => simp [clear,ih]; omega

theorem flush_spec (C : R → R) (M : R → Bool) (ρ : R) (xs : List R) (all : ∀ i, i ∈ xs) :
    (flush C M ρ xs).1 = tagged C M ρ ∧ (flush C M ρ xs).2 = 7*xs.length+1 := by
  constructor
  · funext i
    specialize all i
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      by_cases e : i = j
      · simp [flush,e,color,tagged]
      · simp [flush,e,ih ((List.mem_cons.mp all).resolve_left e)]
  · clear all
    induction xs with
    | nil => simp [flush]
    | cons i xs ih => simp [flush,ih,color]; omega

/-- Options are read as a tag and, on success, one ID. The two IDs
of the answer are written explicitly. -/
def pick (c d : R → F) (C : R → R) (M : R → Bool) (ρ a : R)
    (b g : Option R) : Option (R × R) × ℕ :=
  match b with
  | none => (none,1)
  | some y =>
    let h := (Test.cross c d a).run y
    if h.1 then (some (a,y), 1+1+h.2+1+2)
    else
      match g with
      | none => (none, 1+1+h.2+1+1)
      | some z =>
        let t := (Test.different (F := F) C M ρ z).run a
        (if t.1 then some (a,z) else some (y,z), 1+1+h.2+1+1+1+t.2+1+2)

theorem pick_spec (c d : R → F) (C : R → R) (M : R → Bool) (ρ a : R)
    (b g : Option R) :
    (pick c d C M ρ a b g).1 = choose c d (tagged C M ρ) a b g ∧
      (pick c d C M ρ a b g).2 ≤ 23 := by
  cases b <;> cases g <;>
    simp [pick,Test.run,color,choose,Cross,tagged,sub_eq_zero] <;> split <;> simp
  split_ifs <;> simp_all

end UMP.Root.UnitStep.Stack.ScanCost
