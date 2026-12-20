import UMP.ShellBorder

/-!
# A rectangular block with one more row than columns

Use an arbitrary extra row named none. The slot evaluated against any
column gives the determinant after placing that column at none. No
particular square subblock of the rectangle must be invertible.
-/

namespace UMP.Shell.Border
open Matrix Module

variable {F C : Type*} [Field F] [Fintype C] [DecidableEq C]
    (A : Matrix (Option C) C F)

/-- Adjoin the test column at the distinguished slot. -/
def complete (x : Option C → F) : Matrix (Option C) (Option C) F :=
  Matrix.of fun i j => Option.elim j (x i) (A i)

/-- Signed maximal minors. The scalar convention is fixed for all tests. -/
noncomputable def cofactor : Option C → F := (complete A 0).adjugate none

theorem complete_test (x : Option C → F) :
    cofactor A ⬝ᵥ x = (complete A x).det := by
  change ((complete A 0).adjugate *ᵥ x) none = _
  rw [← cramer_eq_adjugate_mulVec,cramer_apply]
  have h : (complete A 0).updateCol none x = complete A x := by
    ext i j
    cases j <;> simp [complete]
  rw [h]

theorem cofactor_orth (j : C) : cofactor A ⬝ᵥ A.col j = 0 := by
  have h := congrArg (fun D : Matrix (Option C) (Option C) F => D none (some j))
    (adjugate_mul (complete A 0))
  change cofactor A ⬝ᵥ A.col j = _ at h
  simpa [one_apply] using h

omit [DecidableEq C] in
theorem complete_mulVec (x v : Option C → F) :
    complete A x *ᵥ v = v none • x + A *ᵥ (v ∘ some) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_option,complete,mul_comm]

/-- A dependent test makes the square completion singular. -/
theorem complete_regular_iff (x : Option C → F) :
    (complete A x).det ≠ 0 ↔ Function.Injective A.mulVec ∧
      ¬∃ v, A *ᵥ v = x := by
  rw [det_kernel]
  constructor
  · intro h
    constructor
    · refine (zero_kernel _).mpr fun v hv => ?_
      let z : Option C → F := fun i => Option.elim i 0 v
      have e : complete A x *ᵥ z = 0 := by
        rw [complete_mulVec,show z none = 0 from rfl,show z ∘ some = v from rfl,
          zero_smul,hv,add_zero]
      exact funext fun j => congrFun (h z e) (some j)
    · rintro ⟨v,rfl⟩
      let z : Option C → F := fun i => Option.elim i (-1) v
      have e : complete A (A *ᵥ v) *ᵥ z = 0 := by
        rw [complete_mulVec,show z none = -1 from rfl,show z ∘ some = v from rfl,
          neg_one_smul,neg_add_cancel]
      have bad : (-1 : F) = 0 := congrFun (h z e) none
      simp at bad
  · rintro ⟨inj,nx⟩ z hz
    rw [complete_mulVec] at hz
    have hz' : A *ᵥ (z ∘ some) = -(z none • x) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
    have first : z none = 0 := by
      by_contra ne
      apply nx
      refine ⟨-((z none)⁻¹ • (z ∘ some)),?_⟩
      rw [mulVec_neg,mulVec_smul,hz',smul_neg,neg_neg,inv_smul_smul₀ ne]
    rw [first,zero_smul,neg_zero] at hz'
    have last := (zero_kernel _).mp inj _ hz'
    funext i
    cases i with
    | none => exact first
    | some i => exact congrFun last i

/-- In particular all signed maximal minors vanish exactly when the
rectangular block loses column rank. -/
theorem cofactor_ne_iff : cofactor A ≠ 0 ↔ Function.Injective A.mulVec := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, cofactor A i ≠ 0 := Function.ne_iff.mp h
    apply ((complete_regular_iff A (Pi.single i 1)).mp ?_).1
    rwa [← complete_test,dotProduct_single_one]
  · intro inj
    have short : ¬Function.Surjective A.mulVec := by
      intro sur
      have h := LinearMap.finrank_le_finrank_of_surjective (f := A.mulVecLin) sur
      rw [finrank_pi,finrank_pi,Fintype.card_option] at h
      omega
    unfold Function.Surjective at short
    obtain ⟨x,hx⟩ := not_forall.mp short
    intro zero
    exact (complete_regular_iff A x).mpr ⟨inj,hx⟩
      (by rw [← complete_test,zero,zero_dotProduct])

end UMP.Shell.Border
