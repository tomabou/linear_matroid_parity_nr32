import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# A finite-coefficient rectangular matrix algorithm

The inputs are cut into q²-by-q and q-by-q² grids. The coefficient identity
below acts on the grid indices, not on the block entries, so we can use the same
three tables at all depths. All block arrays are materialized. Work is charged
for each scalar location of each materialization, including its linear forms.
-/

open Finset
namespace UMP.Rect

abbrev Sq (q : ℕ) := Fin (q^2)
abbrev LIdx (q : ℕ) := Sq q × Fin q
abbrev RIdx (q : ℕ) := Fin q × Sq q

structure Seed (F : Type) [CommRing F] (q k : ℕ) where
  left : Fin k → LIdx q → F
  right : Fin k → RIdx q → F
  out : Fin k → Sq q → Sq q → F
  law : ∀ x y i j, ∑ t, left t x * right t y * out t i j =
    if x.1 = i ∧ x.2 = y.1 ∧ y.2 = j then 1 else 0

variable {F : Type} [CommRing F] {q k : ℕ}

theorem Seed.cell (R : Seed F q k) (x : LIdx q → F) (y : RIdx q → F)
    (i j : Sq q) :
    ∑ t, (∑ a, R.left t a * x a) * (∑ b, R.right t b * y b) * R.out t i j =
    ∑ h, x (i,h) * y (h,j) := by
  calc
    _ = ∑ t, ∑ a, ∑ b, (R.left t a * R.right t b * R.out t i j) * (x a * y b) := by
      apply sum_congr rfl
      intro t _
      rw [sum_mul_sum, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [sum_mul]
      exact sum_congr rfl (fun b _ => by ring)
    _ = ∑ a, ∑ b, (∑ t, R.left t a * R.right t b * R.out t i j) * (x a * y b) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by
      simp_rw [R.law, Fintype.sum_prod_type]
      simp [ite_mul, ite_and]

@[simp] theorem vec_get {α : Type} {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

/-- Tabulate the rows, then their entries, so that successive probes use stored values.
Expand at the caller before the compiler eta-expands the curried matrix
type. This puts the tabulation outside the two scalar index binders. -/
@[macro_inline] def table {m n : ℕ} (f : Fin m → Fin n → F) : Matrix (Fin m) (Fin n) F :=
  let rows := Vector.ofFn fun i => Vector.ofFn (f i)
  Matrix.of fun i j => (rows.get i).get j

omit [CommRing F] in
@[simp] theorem table_apply {m n : ℕ} (f : Fin m → Fin n → F) (i j) :
    table f i j = f i j := by simp [table]

def join (b n : ℕ) : (Fin b × Fin (b^n)) ≃ Fin (b^(n+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' b n).symm)

abbrev Wide (q n : ℕ) := Fin ((q^2)^n)
abbrev Thin (q n : ℕ) := Fin (q^n)

structure Result (F : Type) (m : ℕ) where
  value : Matrix (Fin m) (Fin m) F
  work : ℕ

/-- The charge convention allows 12 units per summand and 12 more per value,
including scalar loads, stores, arithmetic and constant-time index operations.
A separate charge pays for recording each child call. -/
def nodeWork (q k n : ℕ) : ℕ :=
  2*k*((q^2)^n*q^n)*(12*(q^3+1)) +
    (((q^2)^(n+1))^2)*(12*(k+1)) + 12*(k+1)

def recurrence (q k : ℕ) : ℕ → ℕ
  | 0 => 12
  | n+1 => nodeWork q k n + k * recurrence q k n

/-- The program is a recursion on finite materialized tables. The count sums
the subcalls once each, regardless of how many output entries use them. -/
def evaluate (R : Seed F q k) : (n : ℕ) →
    Matrix (Wide q n) (Thin q n) F → Matrix (Thin q n) (Wide q n) F →
    Result F ((q^2)^n)
  | 0, X, Y => ⟨table (fun i j => X i ⟨0, by simp⟩ * Y ⟨0, by simp⟩ j), 12⟩
  | n+1, X, Y =>
    let w := join (q^2) n
    let l := join q n
    let child := Vector.ofFn (fun t : Fin k =>
      evaluate R n
        (table (fun i h => ∑ a, R.left t a * X (w (a.1,i)) (l (a.2,h))))
        (table (fun h j => ∑ b, R.right t b * Y (l (b.1,h)) (w (b.2,j)))))
    ⟨table (fun i j => ∑ t, (child.get t).value (w.symm i).2 (w.symm j).2 *
      R.out t (w.symm i).1 (w.symm j).1),
      nodeWork q k n + ∑ t, (child.get t).work⟩

theorem evaluate_spec (R : Seed F q k) (n : ℕ)
    (X : Matrix (Wide q n) (Thin q n) F)
    (Y : Matrix (Thin q n) (Wide q n) F) :
    (evaluate R n X Y).value = X * Y ∧ (evaluate R n X Y).work = recurrence q k n := by
  induction n with
  | zero =>
    constructor
    · ext i j
      rw [evaluate, Matrix.mul_apply]
      simp only [table_apply]
      let : Unique (Thin q 0) := (inferInstance : Unique (Fin 1))
      rw [Fintype.sum_unique]
      rfl
    · rfl
  | succ n ih =>
    have ih₁ := fun X Y => (ih X Y).1
    have ih₂ := fun X Y => (ih X Y).2
    constructor
    · ext i j
      simp only [evaluate, table_apply, vec_get, ih₁, Matrix.mul_apply, sum_mul]
      rw [sum_comm, ← (join q n).sum_comp, Fintype.sum_prod_type]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro h _
      have he := R.cell
        (fun a => X (join (q^2) n (a.1, ((join (q^2) n).symm i).2))
          (join q n (a.2,h)))
        (fun b => Y (join q n (b.1,h))
          (join (q^2) n (b.2, ((join (q^2) n).symm j).2)))
        ((join (q^2) n).symm i).1 ((join (q^2) n).symm j).1
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply, sum_mul] using he
    · simp only [evaluate, vec_get, ih₂, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, recurrence]

end UMP.Rect
