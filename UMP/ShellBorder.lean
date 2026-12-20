import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kernel reduction of a border

The rank-deficient branch is part of the statement. The two rectangular
blocks only need to lose column rank simultaneously. No assumption on
the candidate minor or the characteristic is used.
-/

namespace UMP.Shell.Border
open Matrix Sum Module
variable {F U V J : Type*} [Field F] [Fintype U] [Fintype V] [Fintype J]

omit [Fintype U] in
theorem zero_kernel (A : Matrix U V F) :
    Function.Injective A.mulVec ↔ ∀ z, A *ᵥ z = 0 → z = 0 := by
  constructor
  · exact fun h z e => h (e.trans (mulVec_zero A).symm)
  · exact fun h x y e => sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,e,sub_self]))

theorem det_kernel [DecidableEq U] (A : Matrix U U F) :
    A.det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → z = 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,
    zero_kernel]

/-- In the full rank branch the smaller set of columns spans the
orthogonal complement, with dimensions measured over the ground field. -/
theorem solve_orthogonal (Y : Matrix U V F) (W : Matrix U J F)
    (size : Fintype.card U = Fintype.card V + Fintype.card J)
    (orth : Wᵀ * Y = 0) (iy : Function.Injective Y.mulVec)
    (iw : Function.Injective W.mulVec) {x : U → F} (h : Wᵀ *ᵥ x = 0) :
    ∃ y, Y *ᵥ y = x := by
  have eq : LinearMap.range Y.mulVecLin = LinearMap.ker Wᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,rfl⟩
      change Wᵀ *ᵥ (Y *ᵥ y) = 0
      rw [mulVec_mulVec,orth,zero_mulVec]
    · have dim := Wᵀ.mulVecLin.finrank_range_add_finrank_ker
      have hy : Function.Injective Y.mulVecLin := iy
      have hw : Function.Injective W.mulVecLin := iw
      rw [show finrank F (LinearMap.range Wᵀ.mulVecLin) = W.rank from rank_transpose W,
        rank,LinearMap.finrank_range_of_inj hw,finrank_pi,finrank_pi] at dim
      rw [LinearMap.finrank_range_of_inj hy,finrank_pi]
      omega
  have hx : x ∈ LinearMap.ker Wᵀ.mulVecLin := h
  rw [← eq] at hx
  exact hx

theorem block_kernel (X : Matrix U U F) (Y : Matrix U V F) (z : U ⊕ V → F) :
    fromBlocks X Y (-Yᵀ) (0 : Matrix V V F) *ᵥ z = 0 ↔
    X *ᵥ (z ∘ inl) + Y *ᵥ (z ∘ inr) = 0 ∧ Yᵀ *ᵥ (z ∘ inl) = 0 := by
  rw [fromBlocks_mulVec,neg_mulVec,zero_mulVec,add_zero]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (inl i),
      neg_eq_zero.mp (funext fun j => congrFun h (inr j))⟩
  · rintro ⟨h,k⟩
    rw [h,k,neg_zero]
    funext i
    cases i <;> rfl

theorem skew_border_nonsingular_iff [DecidableEq U] [DecidableEq V] [DecidableEq J]
    (X : Matrix U U F) (Y : Matrix U V F) (W : Matrix U J F)
    (size : Fintype.card U = Fintype.card V + Fintype.card J)
    (orth : Wᵀ * Y = 0)
    (joint : Function.Injective Y.mulVec ↔ Function.Injective W.mulVec) :
    (fromBlocks X Y (-Yᵀ) (0 : Matrix V V F)).det ≠ 0 ↔
      (Wᵀ * X * W).det ≠ 0 := by
  have dual : Yᵀ * W = 0 := by simpa using congrArg Matrix.transpose orth
  rw [det_kernel,det_kernel]
  constructor
  · intro good
    have iy : Function.Injective Y.mulVec := by
      refine (zero_kernel _).mpr fun v hv => ?_
      have hz := good (Sum.elim 0 v) ((block_kernel _ _ _).mpr (by
        change X *ᵥ 0 + Y *ᵥ v = 0 ∧ Yᵀ *ᵥ 0 = 0
        simp [hv]))
      exact funext fun j => congrFun hz (inr j)
    have iw := joint.mp iy
    intro z hz
    rw [← mulVec_mulVec,← mulVec_mulVec] at hz
    obtain ⟨y,hy⟩ := solve_orthogonal Y W size orth iy iw hz
    have h := good (Sum.elim (W *ᵥ z) (-y)) ((block_kernel _ _ _).mpr (by
      change X *ᵥ (W *ᵥ z) + Y *ᵥ (-y) = 0 ∧ Yᵀ *ᵥ (W *ᵥ z) = 0
      rw [mulVec_neg,hy,add_neg_cancel,mulVec_mulVec z Yᵀ,dual,zero_mulVec]
      exact ⟨rfl,rfl⟩))
    exact (zero_kernel _).mp iw z (funext fun i => congrFun h (inl i))
  · intro good
    have iw : Function.Injective W.mulVec := by
      refine (zero_kernel _).mpr fun v hv => good v ?_
      rw [← mulVec_mulVec,hv,mulVec_zero]
    have iy := joint.mpr iw
    intro z hz
    obtain ⟨first,last⟩ := (block_kernel _ _ _).mp hz
    obtain ⟨w,hw⟩ := solve_orthogonal W Y (size.trans (Nat.add_comm _ _)) dual iw iy last
    have dead : w = 0 := by
      refine good w ?_
      rw [← mulVec_mulVec,← mulVec_mulVec,hw,eq_neg_of_add_eq_zero_left first,
        mulVec_neg,mulVec_mulVec,orth,zero_mulVec,neg_zero]
    have left : z ∘ inl = 0 := by rw [← hw,dead,mulVec_zero]
    rw [left,mulVec_zero,zero_add] at first
    have right := (zero_kernel _).mp iy _ first
    funext i
    cases i with
    | inl i => exact congrFun left i
    | inr i => exact congrFun right i

end UMP.Shell.Border
