import UMP.ShellBorderFamily
import UMP.ShellRayTests

/-! # Full signed coordinates and the externally visible part -/
namespace UMP.Shell.Border
open Matrix
variable {U V J C F : Type*} [Field F]

def project (p : U → Bool) (w : U → F) (i : U) := if p i then w i else 0

def exposed (p : U → Bool) (W : Matrix U J F) : Matrix U J F :=
  Matrix.of fun i j => project p (W.col j) i

def Screened (p : U → Bool) (X : Matrix U U F) :=
  ∀ i j, X i j ≠ 0 → p i = true ∧ p j = true

variable [Fintype U] {p : U → Bool} {X : Matrix U U F}

theorem external_projection (h : Screened p X) (W : Matrix U J F) :
    Wᵀ * X * W = (exposed p W)ᵀ * X * exposed p W := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,exposed,of_apply,project,col_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hz : X l k = 0
  · simp [hz]
  · simp [(h l k hz).1,(h l k hz).2]

theorem test_coordinates [DecidableEq U] (w : U → F) (f : (U → F) →ₗ[F] F) :
    w ⬝ᵥ (fun i => f (Pi.single i 1)) = f w := by
  have hw : (∑ i, w i • (Pi.single i 1 : U → F)) = w := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa [dotProduct, map_sum, map_smul] using congrArg f hw

variable [Fintype C] [DecidableEq C]
    (A : Matrix (Option C) C F) (keep : Option C → Bool)

noncomputable def visible := project keep (cofactor A)

theorem visible_test (z : Option C → F) :
    visible A keep ⬝ᵥ z = (complete A (project keep z)).det := by
  rw [← complete_test]
  apply Finset.sum_congr rfl
  intro i _
  cases h : keep i <;> simp [visible,project,h]

theorem exposed_ray_of_tests (v : Option C → F)
    (tests : ∀ z, (complete A (project keep z)).det = 0 ↔ v ⬝ᵥ z = 0) :
    ∃ c : Fˣ, visible A keep = c • v := by
  apply UMP.Shell.ray_of_all_tests (F := F)
  intro f
  rw [← test_coordinates _ f,← test_coordinates v f,visible_test]
  exact tests _

end UMP.Shell.Border
