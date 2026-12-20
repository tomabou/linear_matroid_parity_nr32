import UMP.Augment
import UMP.Problem
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exchange in coordinates of an extended independent family
-/

namespace UMP.Augment
open Equiv Finset Module
noncomputable section
open scoped Classical

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem sumExtend_inl {w : ι → V} (h : LinearIndependent F w) (i : ι) :
    Basis.sumExtend h (Sum.inl i) = w i := by
  simp [Basis.sumExtend]
  rfl

section

variable [Fintype ι] [DecidableEq ι]

/-- Matrix of the new family in the old basis. -/
def chart (B : Basis ι F V) (v : ι → V) : Matrix ι ι F :=
  Matrix.of fun i j => B.equivFun (v j) i

theorem chart_det_iff (B : Basis ι F V) (v : ι → V) :
    (chart B v).det ≠ 0 ↔ LinearIndependent F v := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  change LinearIndependent F (B.equivFun.toLinearMap ∘ v) ↔ _
  exact ⟨LinearIndependent.of_comp B.equivFun.toLinearMap, fun h =>
    h.map' _ (LinearMap.ker_eq_bot.mpr B.equivFun.injective)⟩

/-- U is the row set of the exchange. Selected column i is numbered σ⁻¹ i. -/
def exchange (B : Basis ι F V) (v : ι → V) (σ : Perm ι) (U : Finset ι) (i : ι) :=
  if i ∈ U then v (σ⁻¹ i) else B i

theorem exchange_det (B : Basis ι F V) (v : ι → V) (σ : Perm ι) (U : Finset ι) :
    (chart B (exchange B v σ U)).det =
      ((chart B v).submatrix (fun i : ↥U => i.val) (fun i : ↥U => σ⁻¹ i.val)).det := by
  let M := chart B (exchange B v σ U)
  have hcol (i j : ι) (hj : j ∉ U) :
      M i j = if i = j then 1 else 0 := by
    simp only [M, chart, Matrix.of_apply, exchange, ite_eq_right hj,
      Basis.equivFun_self, eq_comm]
  have hcross : ∀ i ∈ U, ∀ j ∉ U, M i j = 0 := by
    intro i hi j hj
    rw [hcol i j hj, ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))]
  have hblock : M.submatrix (fun i : ↥U => i.val) (fun i : ↥U => i.val) =
      (chart B v).submatrix (fun i : ↥U => i.val) (fun i : ↥U => σ⁻¹ i.val) := by
    ext i j
    simp only [M, chart, Matrix.submatrix_apply, Matrix.of_apply, exchange, ite_eq_left j.property]
  have hone : M.submatrix (fun i : {z // z ∉ U} => i.val)
      (fun i : {z // z ∉ U} => i.val) = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, hcol _ _ j.property, Matrix.one_apply, Subtype.val_inj]
  rw [det_split M U hcross, hblock, hone, Matrix.det_one, mul_one]

theorem exchange_iff (B : Basis ι F V) (v : ι → V) (σ : Perm ι) (U : Finset ι) :
    LinearIndependent F (exchange B v σ U) ↔
    ((chart B v).submatrix (fun i : ↥U => i.val) (fun i : ↥U => σ⁻¹ i.val)).det ≠ 0 := by
  rw [← chart_det_iff B, exchange_det]

end
end
end UMP.Augment
