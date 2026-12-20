import UMP.HIShellMenus

/-! # One linear test for a simultaneous change of a row and its column

The determinant of an alternating matrix is not linear in an exposed
vector. Instead solve once in the old matrix and evaluate one new row.
The argument works in characteristic two.
-/
namespace UMP.HI.Face.Stair
open Finset Matrix
variable {F J : Type} [Field F] [DecidableEq J] [Fintype J]

def Alt (M : Matrix J J F) : Prop := ∀ v : J → F, v ⬝ᵥ (M *ᵥ v) = 0

omit [DecidableEq J] in
theorem Alt.swap {M : Matrix J J F} (h : Alt M) (v w : J → F) :
    v ⬝ᵥ (M *ᵥ w) + w ⬝ᵥ (M *ᵥ v) = 0 := by
  rw [add_comm]
  simpa only [mulVec_add,add_dotProduct,dotProduct_add,h v,h w,zero_add,add_zero]
    using h (v+w)

theorem port {M B : Matrix J J F} (p : J) (old : M.det ≠ 0) (a : Alt M) (b : Alt B)
    (off : ∀ i j, i ≠ p → j ≠ p → B i j = M i j) :
    B.det ≠ 0 ↔ B p ⬝ᵥ (M⁻¹ *ᵥ Pi.single p 1) ≠ 0 := by
  let z := M⁻¹ *ᵥ Pi.single p 1
  have solve : M *ᵥ z = Pi.single p 1 := by
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr old),
      one_mulVec]
  have inj := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr old))
  have zp : z p = 0 := by simpa only [solve,dotProduct_single_one] using a z
  have same (v : J → F) (h : v p = 0) (i : J) (hi : i ≠ p) :
      (B *ᵥ v) i = (M *ᵥ v) i := by
    apply sum_congr rfl
    intro j _
    by_cases e : j = p
    · subst j; simp [h]
    · exact congrArg (· * v j) (off i j hi e)
  have only (v : J → F) (h : ∀ i, i ≠ p → v i = 0) : v = Pi.single p (v p) := by
    ext i
    by_cases e : i = p
    · subst i; simp
    · rw [h i e,Pi.single_eq_of_ne e]
  have eq : B *ᵥ z = Pi.single p ((B *ᵥ z) p) := only _ fun i ne => by
    rw [same z zp i ne,solve,Pi.single_eq_of_ne ne]
  change B.det ≠ 0 ↔ (B *ᵥ z) p ≠ 0
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  constructor
  · intro good zero
    have e : z = 0 := good (by rw [eq,zero]; simp)
    have u := congrFun solve p
    simp [e] at u
  intro nz
  have ker (v : J → F) (h : B *ᵥ v = 0) : v = 0 := by
    have f := b.swap z v
    rw [h,dotProduct_zero,zero_add,eq,dotProduct_single] at f
    have vp := (mul_eq_zero.mp f).resolve_right nz
    let c := (M *ᵥ v) p
    have mul : M *ᵥ v = Pi.single p c := only _ fun i ne => by
      rw [← same v vp i ne,h]; rfl
    have e : v = c • z := by
      apply inj
      rw [mul,mulVec_smul,solve]
      ext i
      by_cases hi : i = p
      · subst i; simp
      · simp [Pi.single_eq_of_ne hi]
    have val := congrFun h p
    rw [e,mulVec_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at val
    rw [e,(mul_eq_zero.mp val).resolve_right nz,zero_smul]
  intro v w e
  exact sub_eq_zero.mp (ker (v-w) (by rw [mulVec_sub,e,sub_self]))

end UMP.HI.Face.Stair
