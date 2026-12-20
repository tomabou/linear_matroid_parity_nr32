import UMP.FrozenTree
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Normalization by reverse insertion order

The matrix here is the rectangular block of the alternating chart. Every
auxiliary pair supplies one row and one column, including when the tip is
the column. We keep the old indices while evaluating a Schur complement.
The final determinant theorem holds simultaneously for every residual
choice of rows and columns, in particular for singular minors.
-/

namespace UMP.Frozen

open Finset

variable {V F : Type*}

structure Pivot (V : Type*) where
  row : V
  col : V
  tipRow : Bool

namespace Pivot

variable [Field F]

def eliminate (p : Pivot V) (A : V → V → F) (x y : V) : F :=
  A x y - A x p.col * (A p.row p.col)⁻¹ * A p.row y

/-- The earlier tip q has no contact with the later insertion p. -/
def Avoids (q : Pivot V) (A : V → V → F) (p : Pivot V) : Prop :=
  if q.tipRow then A q.row p.col = 0 else A p.row q.col = 0

/-- This is a check on the initial matrix, before any elimination. -/
def Reverse (A : V → V → F) : List (Pivot V) → Prop
  | [] => True
  | p :: ps => A p.row p.col ≠ 0 ∧ (∀ q ∈ ps, q.Avoids A p) ∧ Reverse A ps

def run (A : V → V → F) : List (Pivot V) → V → V → F
  | [] => A
  | p :: ps => run (p.eliminate A) ps

def factors (A : V → V → F) (ps : List (Pivot V)) : F :=
  (ps.map fun p => A p.row p.col).prod

variable {p q : Pivot V} {A : V → V → F} {ps : List (Pivot V)}

theorem Avoids.diagonal (h : q.Avoids A p) :
    p.eliminate A q.row q.col = A q.row q.col := by
  unfold Avoids at h
  split at h <;> simp [eliminate, h]

theorem Avoids.preserve (h : q.Avoids A p) {r : Pivot V} (h' : q.Avoids A r) :
    q.Avoids (p.eliminate A) r := by
  cases he : q.tipRow <;> simp [Avoids, he] at h h' ⊢ <;> simp [eliminate, h, h']

theorem Reverse.transfer (h : Reverse A ps) (hp : ∀ q ∈ ps, q.Avoids A p) :
    Reverse (p.eliminate A) ps := by
  induction ps with
  | nil => trivial
  | cons q qs ih =>
    have hq := hp q List.mem_cons_self
    exact ⟨hq.diagonal.trans_ne h.1,
      fun r hr => (hp r (List.mem_cons_of_mem _ hr)).preserve (h.2.1 r hr),
      ih h.2.2 (fun r hr => hp r (List.mem_cons_of_mem _ hr))⟩

theorem Reverse.filtered (h : Reverse A ps) (keep : Pivot V → Bool) :
    Reverse A (ps.filter keep) := by
  induction ps with
  | nil => trivial
  | cons p qs ih =>
    rw [List.filter_cons]
    split
    · exact ⟨h.1, fun q hq => h.2.1 q (List.mem_filter.mp hq).1, ih h.2.2⟩
    · exact ih h.2.2

theorem Reverse.nonzero (h : Reverse A ps) : factors A ps ≠ 0 := by
  induction ps with
  | nil => exact one_ne_zero
  | cons p qs ih => exact mul_ne_zero h.1 (ih h.2.2)

theorem preserve_factors (hp : ∀ q ∈ ps, q.Avoids A p) :
    factors (p.eliminate A) ps = factors A ps := by
  unfold factors
  exact congrArg List.prod (List.map_congr_left fun q hq => (hp q hq).diagonal)

section Determinants

variable {n : ℕ}

def pad (side : Pivot V → V) (u : Fin n → V) :
    (ps : List (Pivot V)) → Fin (n + ps.length) → V
  | [] => u
  | p :: ps => Fin.cons (α := fun _ => V) (side p) (pad side u ps)

def block (A : V → V → F) (ps : List (Pivot V)) (u v : Fin n → V) :
    Matrix (Fin (n + ps.length)) (Fin (n + ps.length)) F :=
  Matrix.of fun i j => A (pad row u ps i) (pad col v ps j)

def shift (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  (Equiv.optionEquivSumPUnit (Fin m)).symm.trans (finSuccEquiv m).symm

theorem shift_left (m : ℕ) (i : Fin m) : shift m (.inl i) = i.succ := rfl

theorem shift_right (m : ℕ) (i : Unit) : shift m (.inr i) = 0 := rfl

/-- One actual pivot, with matching row and column permutations. -/
theorem det_cons (hp : A p.row p.col ≠ 0) (ps : List (Pivot V)) (u v : Fin n → V) :
    (block A (p :: ps) u v).det =
      A p.row p.col * (block (p.eliminate A) ps u v).det := by
  let B : Matrix (Fin (n + ps.length)) Unit F :=
    Matrix.of fun i _ => A (pad row u ps i) p.col
  let C : Matrix Unit (Fin (n + ps.length)) F :=
    Matrix.of fun _ j => A p.row (pad col v ps j)
  let D : Matrix Unit Unit F := Matrix.of fun _ _ => A p.row p.col
  let I : Matrix Unit Unit F := Matrix.of fun _ _ => (A p.row p.col)⁻¹
  let inv : Invertible D := ⟨I, by
    ext i j
    simp [D, I, Matrix.mul_apply, inv_mul_cancel₀ hp], by
    ext i j
    simp [D, I, Matrix.mul_apply, mul_inv_cancel₀ hp]⟩
  let e := shift (n + ps.length)
  have he : (block A (p :: ps) u v).submatrix e e =
      Matrix.fromBlocks (block A ps u v) B C D := by
    ext i j
    cases i <;> cases j <;>
      simp [block, B, C, D, e, shift_left, shift_right, pad]
  have sc : block A ps u v - B * ⅟D * C = block (p.eliminate A) ps u v := by
    change block A ps u v - B * I * C = _
    ext i j
    simp [block, B, I, C, Matrix.mul_apply, eliminate]
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks₂₂, sc, Matrix.det_unique]
  rfl

/-- Every Schur step is legal and the ratio is the product of the original
diagonal entries. The proof applies to every subsequence via Reverse.filtered. -/
theorem Reverse.det_block (h : Reverse A ps) (u v : Fin n → V) :
    (block A ps u v).det = factors A ps *
      (Matrix.of fun i j => run A ps (u i) (v j)).det := by
  induction ps generalizing A with
  | nil => simp [block, pad, run, factors]
  | cons p qs ih =>
    rw [det_cons h.1, ih (h.2.2.transfer h.2.1), preserve_factors h.2.1, run]
    simp [factors, mul_assoc]

theorem Reverse.nonsingular_iff (h : Reverse A ps) (u v : Fin n → V) :
    (block A ps u v).det ≠ 0 ↔ (Matrix.of fun i j => run A ps (u i) (v j)).det ≠ 0 := by
  rw [h.det_block]
  simp [h.nonzero]

end Determinants
end Pivot

namespace Chart

variable [DecidableEq V] {D : Chart V}

theorem dist_triangle (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H) (x y z : V) :
    D.dist x z ≤ D.dist x y + D.dist y z := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun H hH => ?_
  have nn := hw H hH
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> by_cases hz : z ∈ H <;>
    simp [Cross, hx, hy, hz] <;> omega

theorem dist_vanish {x y : V} (h : ∀ H ∈ D.cuts, ¬ Cross H (x, y)) :
    D.dist x y = 0 := by
  exact sum_eq_zero fun H hH => by simp [h H hH]

theorem dist_comm (D : Chart V) (x y : V) : D.dist x y = D.dist y x := by
  unfold dist
  refine sum_congr rfl fun H _ => ?_
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [Cross, hx, hy]

def Neutral (D : Chart V) (p : Pivot V) : Prop :=
  D.slack (p.row, p.col) = 0 ∧ ∀ H ∈ D.cuts, ¬ Cross H (p.row, p.col)

variable [Field F] {A : V → V → F}

/-- The edge inequality is preserved by a neutral Schur pivot. -/
theorem Feasible.eliminate (h : D.Feasible A) (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H)
    {p : Pivot V} (hp : D.Neutral p) : D.Feasible (p.eliminate A) := by
  intro x y hxy
  by_cases old : A x y ≠ 0
  · exact h x y old
  have a : A x p.col ≠ 0 := by
    intro z
    exact hxy (by simp [Pivot.eliminate, not_ne_iff.mp old, z])
  have b : A p.row y ≠ 0 := by
    intro z
    exact hxy (by simp [Pivot.eliminate, not_ne_iff.mp old, z])
  have ha := h x p.col a
  have hb := h p.row y b
  have c := hp.1
  have d := dist_vanish hp.2
  have e := D.dist_comm p.row p.col
  have t := dist_triangle hw x p.col y
  have t' := dist_triangle hw p.col p.row y
  have v := D.price_edge x y
  have w := D.price_edge x p.col
  have z := D.price_edge p.row y
  have s := D.price_edge p.row p.col
  omega

theorem Feasible.run (h : D.Feasible A) (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H)
    {ps : List (Pivot V)} (hp : ∀ p ∈ ps, D.Neutral p) : D.Feasible (Pivot.run A ps) := by
  induction ps generalizing A with
  | nil => exact h
  | cons p qs ih =>
    exact ih (h.eliminate hw (hp p List.mem_cons_self))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))

end Chart
end UMP.Frozen
