import UMP.ShellVisibleFamily

/-! # The empty support can expose a tip only

Place the surplus side first. Every tip on this side must take a bud
on the opposite side, except the slot used by the test. All complete
auxiliary pairs contribute one tip and one bud. No matching on the
internal block is assumed.
-/
namespace UMP.Shell.Border
open Matrix Finset
variable {F C : Type*} [Field F] [Fintype C] [DecidableEq C]
    (A : Matrix (Option C) C F) (keep : Option C → Bool)

theorem cofactor_tip {tips : Finset (Option C)} {buds : Finset C}
    (count : buds.card < tips.card)
    (closed : ∀ i ∈ tips, ∀ j, A i j ≠ 0 → j ∈ buds)
    (z : Option C) (nz : cofactor A z ≠ 0) : z ∈ tips := by
  by_contra hz
  have det : (complete A (Pi.single z 1)).det ≠ 0 := by
    simpa [← complete_test,dotProduct,Pi.single_apply] using nz
  rw [det_apply'] at det
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero det
  have prod (i : Option C) : complete A (Pi.single z 1) i (σ.symm i) ≠ 0 := by
    simpa using (prod_ne_zero_iff.mp (right_ne_zero_of_mul ne)) (σ.symm i) (mem_univ _)
  have bound : tips.card ≤ (buds.image some).card := by
    refine card_le_card_of_injOn σ.symm ?_ σ.symm.injective.injOn
    intro i hi
    have h := prod i
    cases e : σ.symm i with
    | none =>
      have diff : i ≠ z := fun eq => hz (eq ▸ hi)
      simp [e,complete,Pi.single_apply,diff] at h
    | some j =>
      rw [e] at h
      exact mem_image_of_mem _ (closed i hi j h)
  exact (not_lt_of_ge (bound.trans card_image_le)) count

theorem visible_tip {tips : Finset (Option C)} {buds : Finset C}
    (count : buds.card < tips.card)
    (closed : ∀ i ∈ tips, ∀ j, A i j ≠ 0 → j ∈ buds)
    (tip : Option C) (hide : ∀ z ∈ tips, z ≠ tip → keep z = false) :
    ∀ j, j ≠ tip → visible A keep j = 0 := by
  intro j ne
  by_cases nz : cofactor A j = 0
  · simp [visible,project,nz]
  · simp [visible,project,hide j (cofactor_tip A count closed j nz) ne]

theorem visible_axis {tips : Finset (Option C)} {buds : Finset C}
    (count : buds.card < tips.card)
    (closed : ∀ i ∈ tips, ∀ j, A i j ≠ 0 → j ∈ buds)
    (tip : Option C) (hide : ∀ z ∈ tips, z ≠ tip → keep z = false) :
    visible A keep = visible A keep tip • (Pi.single tip 1 : Option C → F) := by
  ext i
  by_cases e : i = tip
  · simp [e]
  · simp [visible_tip A keep count closed tip hide i e,e]

end UMP.Shell.Border
