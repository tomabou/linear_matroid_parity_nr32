import UMP.Dictionary
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact block restoration

The donor columns replace the first block of an ordered basis. We read the
coordinates of the removed vectors and an arbitrary family of extra columns.
The result includes the three moved blocks and the Schur complement.
-/

namespace UMP.Panels
open Module Matrix
noncomputable section

variable {F V I J K L P Q : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Coordinates of v in basis B, with rows in order e. -/
def coords [Finite I] (B : Basis I F V) (e : J → I) (v : K → V) : Matrix J K F :=
  Matrix.of fun i j => B.equivFun (v j) (e i)

/-- Passing through an intermediate basis preserves the coordinate table. -/
theorem compose [Finite I] [Fintype K] [Fintype L]
    (B : Basis I F V) (C : Basis L F V) (u : J → I) (e : K ≃ L) (v : P → V) :
    coords B u (C ∘ e) * coords C e v = coords B u v := by
  ext i j
  have h := congrFun (congrArg B.equivFun (C.sum_repr (v j))) (u i)
  simp only [map_sum, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [Matrix.mul_apply]
  refine Eq.trans (Fintype.sum_equiv e _ _ ?_) h
  intro k
  simp only [coords, Matrix.of_apply, Function.comp_apply, Basis.equivFun_apply, mul_comm]

section

variable [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def pivot (U : Matrix P P F) (B : Matrix P K F) (G : Matrix Q P F) (D : Matrix Q K F) :
    Matrix (P ⊕ Q) (P ⊕ K) F :=
  fromBlocks U⁻¹ (U⁻¹ * B) (-(G * U⁻¹)) (D - G * U⁻¹ * B)

theorem left_inverse (U : Matrix P P F) (G : Matrix Q P F) (hu : U.det ≠ 0) :
    fromBlocks U⁻¹ (0 : Matrix P Q F) (-(G * U⁻¹)) 1 *
    fromBlocks U 0 G 1 = (1 : Matrix (P ⊕ Q) (P ⊕ Q) F) := by
  rw [fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu)]
  simp

theorem solve {U : Matrix P P F} {B : Matrix P K F} {G : Matrix Q P F} {D : Matrix Q K F}
    {X : Matrix (P ⊕ Q) (P ⊕ K) F}
    (hu : U.det ≠ 0) (h : fromBlocks U 0 G 1 * X = fromBlocks 1 B 0 D) :
    X = pivot U B G D := by
  calc
    X = (1 : Matrix (P ⊕ Q) (P ⊕ Q) F) * X := (Matrix.one_mul _).symm
    _ = _ := by
      rw [← left_inverse U G hu, Matrix.mul_assoc, h, fromBlocks_multiply]
      simp [pivot, sub_eq_add_neg, add_comm]

variable [Fintype I] [Fintype J] [DecidableEq I]

/-- Numerical update for any basis replacement, with no parity
restriction on an intermediate panel. -/
theorem coordinates_after
    (B : Basis I F V) (C : Basis J F V) (u : (P ⊕ Q) ≃ I) (e : (P ⊕ Q) ≃ J)
    (v : K → V) (fresh : P → V)
    (hn : ∀ i, C (e (.inl i)) = fresh i)
    (ho : ∀ i, C (e (.inr i)) = B (u (.inr i)))
    (hu : (coords B (u ∘ Sum.inl) fresh).det ≠ 0) :
    coords C e (Sum.elim (B ∘ u ∘ Sum.inl) v) =
      pivot (coords B (u ∘ Sum.inl) fresh) (coords B (u ∘ Sum.inl) v)
        (coords B (u ∘ Sum.inr) fresh) (coords B (u ∘ Sum.inr) v) := by
  have hc : coords B u (C ∘ e) = fromBlocks (coords B (u ∘ Sum.inl) fresh)
      (0 : Matrix P Q F) (coords B (u ∘ Sum.inr) fresh) 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [coords, hn, ho, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hr : coords B u (Sum.elim (B ∘ u ∘ Sum.inl) v) =
      fromBlocks 1 (coords B (u ∘ Sum.inl) v) 0 (coords B (u ∘ Sum.inr) v) := by
    ext i j
    cases i <;> cases j <;>
      simp [coords, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  apply solve hu
  rw [← hc, compose, hr]

end
end
end UMP.Panels
