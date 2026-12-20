import UMP.ShellOrder

namespace UMP.Shell
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

theorem ray_of_all_tests (u v : E)
    (h : ∀ z : E →ₗ[F] F, z u = 0 ↔ z v = 0) :
    ∃ c : Fˣ, u = c • v := by
  by_cases hv : v = 0
  · refine ⟨1, ?_⟩
    rw [hv,smul_zero]
    by_contra hu
    obtain ⟨z,nz⟩ := Module.Projective.exists_dual_ne_zero F hu
    exact nz ((h z).mpr (by rw [hv,map_zero]))
  obtain ⟨z,hz⟩ := Module.Projective.exists_dual_ne_zero F hv
  have hu := mt (h z).mp hz
  refine ⟨Units.mk0 (z u / z v) (div_ne_zero hu hz), ?_⟩
  change u = (z u / z v) • v
  by_contra neq
  obtain ⟨w,hw⟩ := Module.Projective.exists_dual_ne_zero F (sub_ne_zero.mpr neq)
  have eq := (h (z v • w - w v • z)).mpr (by simp [mul_comm])
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at eq
  apply hw
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff hz]
  exact (mul_comm _ _).trans (eq.trans (mul_comm _ _))

end UMP.Shell
