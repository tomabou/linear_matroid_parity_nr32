import UMP.HIShellSurfaceRun
import UMP.HICutContractPhase

/-! # Rectangular and square alternating tests over an arbitrary field -/

namespace UMP.HI.Face.Stair.Direct
open Finset Matrix Sum
variable {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]

def skew (K : Matrix I J F) : Matrix (I ⊕ J) (I ⊕ J) F :=
  fromBlocks 0 K (-K.transpose) 0

theorem skew_card {K : Matrix I J F} (nz : (skew K).det ≠ 0) :
    Fintype.card I = Fintype.card J := by
  rw [Matrix.det_apply'] at nz
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero nz
  have hit (u) : skew K (σ u) u ≠ 0 := fun z => hs (by
    rw [prod_eq_zero (f := fun i => skew K (σ i) i) (mem_univ u) z,mul_zero])
  let f : I ⊕ J → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let g : I ⊕ J → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have eq : ∀ u, f (σ u) = g u := by
    intro u
    have e := hit u
    cases h : σ u <;> cases u <;> simp [h,skew,f,g] at e ⊢
  have e := Equiv.sum_comp σ f
  simp_rw [eq] at e
  simpa [Fintype.sum_sum_type,f,g] using e.symm

theorem skew_square (K : Matrix I I F) : (skew K).det ≠ 0 ↔ K.det ≠ 0 := by
  have t : (skew K).det * (skew K).det ≠ 0 ↔ K.det ≠ 0 := by
    rw [← det_mul,skew,fromBlocks_multiply]
    simp [det_mul,det_neg]
  simpa using t

theorem skew_iff (K : Matrix I J F) :
    (skew K).det ≠ 0 ↔ ∃ e : I ≃ J, (K.submatrix id e).det ≠ 0 := by
  have eq (e : I ≃ J) : (skew K).det ≠ 0 ↔ (K.submatrix id e).det ≠ 0 := by
    let p := Equiv.sumCongr (Equiv.refl I) e
    have h : (skew K).submatrix p p = skew (K.submatrix id e) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [← det_submatrix_equiv_self p, h, skew_square]
  constructor
  · intro nz
    let e := Fintype.equivOfCardEq (skew_card nz)
    exact ⟨e,(eq e).mp nz⟩
  · rintro ⟨e,h⟩
    exact (eq e).mpr h

end UMP.HI.Face.Stair.Direct
