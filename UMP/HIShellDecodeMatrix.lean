import UMP.ShellChainMinorAppend

/-! # Matrix identities used in decoding a path -/
namespace UMP.Shell.Chain
open Matrix Sum
variable {F U J K : Type*} [Field F] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

theorem residual_equiv (M : Matrix U U F) (f : J → U) (e : K ≃ J) :
    residual M (f ∘ e) = residual M f := by
  unfold residual
  change M - (M.submatrix id f).submatrix id e *
    ((M.submatrix f f).submatrix e e)⁻¹ * (M.submatrix f id).submatrix e id = _
  rw [inv_submatrix_equiv,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

theorem residual_empty [IsEmpty J] (M : Matrix U U F) (f : J → U) :
    residual M f = M := by
  ext i j
  simp [residual,mul_apply]

end UMP.Shell.Chain
