import UMP.PanelsGaussian

/-!
# Selecting a nonsingular small block

The row order may be prescribed. We only take columns from the
planned exchange. The remaining block is nonsingular after the pivot.
-/

namespace UMP.Panels
open Matrix Module Augment
noncomputable section

variable {F I P Q : Type} [Field F] [Fintype I] [Fintype P] [DecidableEq P]

theorem choose_columns {A : Matrix P I F} (hA : LinearIndependent F A.row) :
    ∃ t : Finset I, ∃ e : P ≃ ↥t, (A.submatrix id (Subtype.val ∘ e)).det ≠ 0 := by
  classical
  let u := (Fintype.equivFin P).symm
  let f := (Fintype.equivFin I).symm
  let js := (List.finRange (Fintype.card I)).map f
  have hall (j : I) : j ∈ js :=
    List.mem_map.mpr ⟨f.symm j, List.mem_finRange _, f.apply_symm_apply j⟩
  let B := A.submatrix u id
  have hi : LinearIndependent F B.row := hA.comp u u.injective
  obtain ⟨_,hc,hd⟩ := Gaussian.scan_spec hi hall
  let t := (Gaussian.scan B js).chosen
  let q : Fin (Fintype.card P) ≃ ↥t := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hc.symm)
  let e := u.symm.trans q
  refine ⟨t,e,?_⟩
  rw [← det_submatrix_equiv_self u]
  have he : (A.submatrix id (Subtype.val ∘ e)).submatrix u u =
      B.submatrix id (Subtype.val ∘ q) := by
    ext i j
    simp [B,e]
  rw [he]
  exact hd q

variable [DecidableEq I] [Fintype Q] [DecidableEq Q]

theorem reorder {A : Matrix I I F} (hA : A.det ≠ 0) (u v : P ≃ I) :
    (A.submatrix u v).det ≠ 0 := by
  intro h
  apply hA
  have he : (A.submatrix u v).submatrix id (u.trans v.symm) = A.submatrix u u := by
    ext i j
    simp
  rw [← det_submatrix_equiv_self u A, ← he, det_permute', h, mul_zero]

theorem residual {U : Matrix P P F} {B : Matrix P Q F} {G : Matrix Q P F}
    {D : Matrix Q Q F} (h : (fromBlocks U B G D).det ≠ 0) (hu : U.det ≠ 0) :
    (D - G * U⁻¹ * B).det ≠ 0 := by
  let := Matrix.invertibleOfIsUnitDet U (isUnit_iff_ne_zero.mpr hu)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at h
  exact (mul_ne_zero_iff.mp h).2

def schur (A : Matrix (P ⊕ Q) (P ⊕ Q) F) : Matrix Q Q F :=
  A.toBlocks₂₂ - A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂

/-- Given a nonsingular exchange minor and any designated initial block
of rows, some column order yields a nonsingular pivot and residual. -/
theorem small_pivot {A : Matrix I I F} (hA : A.det ≠ 0) (u : P ⊕ Q ≃ I) :
    ∃ v : P ⊕ Q ≃ I, (A.submatrix u v).toBlocks₁₁.det ≠ 0 ∧
      (schur (A.submatrix u v)).det ≠ 0 := by
  have hi : LinearIndependent F (A.submatrix (u ∘ Sum.inl) id).row :=
    (linearIndependent_rows_of_det_ne_zero hA).comp (u ∘ Sum.inl)
      (u.injective.comp Sum.inl_injective)
  obtain ⟨t,e,ht⟩ := choose_columns hi
  have hc : Fintype.card Q = Fintype.card {i : I // i ∉ t} := by
    have h₁ := Fintype.card_congr u
    rw [Fintype.card_sum] at h₁
    have h₂ := Fintype.card_congr e
    rw [Fintype.card_subtype_compl (fun i : I => i ∈ t)]
    omega
  let f := Fintype.equivOfCardEq hc
  let v := (Equiv.sumCongr e f).trans (Equiv.sumCompl (fun i : I => i ∈ t))
  have hu : (A.submatrix u v).toBlocks₁₁.det ≠ 0 := ht
  refine ⟨v,hu,residual ?_ hu⟩
  rw [fromBlocks_toBlocks]
  exact reorder hA _ _

end
end UMP.Panels
