import UMP.HIShellLinkProfile

/-! # External tests and recovery of a crossing with two nonzero cofactors -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

theorem coefficient_slot (B : Matrix I I F) (p i : I) :
    coefficient B p i = Restore.slotCofactor B.transpose p i := by
  rw [coefficient,Restore.slotCofactor,updateRow_transpose,det_transpose]

theorem row_probe (D : Matrix I I F) (p : I) (y : I → F) :
    (D.updateRow p y).det = ∑ j, y j * Restore.slotCofactor D p j := by
  have h : ∑ j, y j • (Pi.single j 1 : I → F) = y := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  change rowDet D p y = _
  conv => lhs; rw [← h,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  rfl

def query (M : Matrix I I F) (C : Finset I) (D : Matrix I I F) (p : I) :
    (I → F) →ₗ[F] F where
  toFun v := ∑ i, v i * ∑ j ∈ Cᶜ, M i j * Restore.slotCofactor D p j
  map_add' _ _ := by simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc,mul_sum]

theorem query_apply (M : Matrix I I F) (R C X : Finset I) (σ : Equiv.Perm I) (p : I) :
    query M C (outside M R C σ) p (terminal (inside M R σ) p X) =
      (collapse M R C X σ p).det := by
  let D := outside M R C σ
  let B := inside M R σ
  change (∑ i, terminal B p X i * ∑ j ∈ Cᶜ, M i j * Restore.slotCofactor D p j) =
    rowDet D p (∑ i ∈ X, coefficient B p i • entry M C i)
  rw [map_sum]
  simp only [terminal_apply,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  congr 1
  change _ = (D.updateRow p (entry M C i)).det
  rw [row_probe]
  simp only [entry,ite_mul,zero_mul]
  rw [← sum_subset (subset_univ (Cᶜ)) (by
    intro j _ m
    have a : j ∈ C := by simpa using m
    simp [a])]
  refine sum_congr rfl fun j hj => ?_
  simp [(mem_compl.mp hj)]

theorem query_witness {B D : Matrix I I F} (h :
    query M C D p (terminal B p X) ≠ 0) :
    ∃ i ∈ X, ∃ j ∉ C, M i j ≠ 0 ∧
      Restore.slotCofactor B.transpose p i ≠ 0 ∧ Restore.slotCofactor D p j ≠ 0 := by
  change (∑ i, terminal B p X i * ∑ j ∈ Cᶜ, M i j * Restore.slotCofactor D p j) ≠ 0 at h
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  rw [terminal_apply,coefficient_slot] at a
  split at a
  · obtain ⟨j,m,e⟩ := exists_ne_zero_of_sum_ne_zero b
    exact ⟨i,by assumption,j,mem_compl.mp m,(mul_ne_zero_iff.mp e).1,a,(mul_ne_zero_iff.mp e).2⟩
  · contradiction

end UMP.Shell.Contact
