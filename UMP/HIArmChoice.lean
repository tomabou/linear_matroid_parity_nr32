import UMP.HIGridScan

/-! # Recover alternative parents for a real middle pair -/

namespace UMP.HI.Bulk

variable {V R : Type} [DecidableEq R]

/-- Find two distinct roots using at most two linear searches. -/
def separate (root : V → R) : List V → List V → Option (V × V)
  | a :: as', b :: bs =>
    match (b :: bs).find? (fun y => root a != root y) with
    | some y => some (a,y)
    | none => (as'.find? (fun x => root x != root b)).map (fun x => (x,b))
  | _,_ => none

theorem separate_none (root : V → R) (a b : List V) :
    separate root a b = none ↔ ∀ x ∈ a, ∀ y ∈ b, root x = root y := by
  cases a with
  | nil => simp [separate]
  | cons a l =>
    cases b with
    | nil => simp [separate]
    | cons b m =>
      rw [separate]
      cases h : (b :: m).find? (fun y => root a != root y) with
      | some y =>
        have mem := List.mem_of_find?_eq_some h
        have diff := List.find?_some h
        simp only [bne_iff_ne] at diff
        exact ⟨fun e => (by cases e),fun all => (diff (all a List.mem_cons_self y mem)).elim⟩
      | none =>
        have same : ∀ y ∈ b :: m, root a = root y := by simpa using List.find?_eq_none.mp h
        simp only [Option.map_eq_none_iff,List.find?_eq_none]
        constructor
        · intro p x hx y hy
          rcases List.mem_cons.mp hx with rfl|mem
          · exact same _ hy
          · have eq : root x = root b := by simpa using p x mem
            exact eq.trans ((same _ List.mem_cons_self).symm.trans (same _ hy))
        · intro p x hx
          simp [p x (List.mem_cons_of_mem a hx) b List.mem_cons_self]

end UMP.HI.Bulk

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Candidates

def centers (s : UMP.Selection n) (j : ℕ) :=
  labels (if j % 2 = 0 then sᶜ else s)

def parents (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F) (j : ℕ) :=
  axis s t (if j % 2 = 0 then 0 else 1)

theorem arm_bound (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (centers s j).length * (2*(parents s t j).length + 1) ≤ 2*n*r+n := by
  obtain ⟨row,col⟩ := axis_bound hs bound hit
  have small (w : UMP.Selection n) : w.card ≤ n := by simpa using card_le_univ w
  rw [centers,parents,length_labels,mul_add,mul_one]
  apply Nat.add_le_add _ (small _)
  by_cases even : j % 2 = 0
  · rw [ite_eq_left even,ite_eq_left even]
    exact (Nat.mul_le_mul (small _) (Nat.mul_le_mul_left 2 row)).trans_eq (by ring)
  · rw [ite_eq_right even,ite_eq_right even]
    rw [← mul_assoc,mul_comm s.card]
    exact (Nat.mul_le_mul hs.bound col).trans_eq (Nat.mul_comm _ _)

/-- Each of the two scans reads one table entry per live vertex on the
opposite side. Keep prefixes of the right height with untouched names. -/
def arms (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (u : UMP.Selection n) (i : Fin n) (b : Bool) (L : List (Vertex n r (N+1))) :=
  L.filter fun z =>
    let c : Vertex n r (N+1) := .inl (i,b)
    let val := if j % 2 = 0 then t.A z c else t.A c z
    val != 0 && t.labeled z && (setup s ∅ N).height t z == j &&
      decide (Disjoint (insert i (s ∆ u)) (UMP.Reserve.names (t.path z)))

def rewire (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (u : UMP.Selection n) (i : Fin n) (L : List (Vertex n r (N+1))) :=
  let exits := separate (fun z => (t.path z).head?)
    (arms s t j u i false L) (arms s t j u i true L)
  exits.map fun e => u ∆ insert i (UMP.Reserve.names (t.path e.1 ++ t.path e.2))

theorem no_rewire (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (i : Fin n) (L : List (Vertex n r (N+1))) :
    rewire s t j u i L = none ↔ ∀ x ∈ arms s t j u i false L,
      ∀ y ∈ arms s t j u i true L, (t.path x).head? = (t.path y).head? := by
  simp only [rewire,Option.map_eq_none_iff,separate_none]

end UMP.HI.Bulk
