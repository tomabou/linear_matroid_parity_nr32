import UMP.HIUndoOwners
import UMP.HIUndoCuts
import UMP.HIMergeRankTail

/-! # Total membership visits over all positive cuts

This charge includes original and reserve vertices. Distinct positive
cuts containing a given name have different timestamps below j. This
bounds the total visits even with a factor j per incidence.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem Source.positive_depth (src : Source h t j ps) (v : Node n r N) :
    ((cuts s Z t j).filter fun H => v ∈ H).card ≤ j := by
  apply le_trans _ (card_range j).le
  refine card_le_card_of_injOn t.tick ?_ ?_
  · intro H m
    exact mem_range.mpr (cut_tick_lt (mem_filter.mp m).1)
  intro H m K k eq
  obtain ⟨mh,p⟩ := mem_filter.mp m
  obtain ⟨mk,q⟩ := mem_filter.mp k
  exact src.cut_tick_eq mh mk p q eq

theorem Source.positive_volume (src : Source h t j ps) :
    (∑ H ∈ cuts s Z t j, H.card) ≤ Fintype.card (Node n r N) * j := by
  calc
    _ = ∑ H ∈ cuts s Z t j, ∑ v, if v ∈ H then 1 else 0 := by
      refine sum_congr rfl fun H _ => ?_
      rw [← sum_filter, show univ.filter (fun v => v ∈ H) = H by ext; simp]
      simp
    _ ≤ ∑ _ : Node n r N, j := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact src.positive_depth v
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

theorem Source.positive_volume_short (src : Source h t j ps)
    (bound : N = 2*n+r) (dim : r ≤ 2*n) (lo : 2 ≤ j) (hi : j < longLayer r) :
    (∑ H ∈ cuts s Z t j, H.card) * j ≤ 14*(n*r) := by
  have sq : j*j ≤ r := by
    have root : j ≤ (r-1).sqrt := by unfold longLayer at hi; omega
    exact (Nat.le_sqrt.mp root).trans (Nat.sub_le _ _)
  have cap : Fintype.card (Node n r N) ≤ 14*n := by
    have lim : Fintype.card (Node n r N) ≤ 2*n+r+2*(N+1) := by
      simpa using Fintype.card_le_of_injective (fun u : Node n r N =>
        (⟨wallID u,wallID_lt u⟩ : Fin (2*n+r+2*(N+1)))) (fun _ _ e => wallID_inj (congrArg Fin.val e))
    have := Nat.sqrt_le_self (r-1)
    unfold longLayer at hi
    omega
  apply (Nat.mul_le_mul_right _ src.positive_volume).trans
  rw [Nat.mul_assoc,← Nat.mul_assoc 14]
  exact Nat.mul_le_mul cap sq

theorem Contacts.owner_work_times (a : Contacts h t j ps)
    (bound : N = 2*n+r) (dim : r ≤ 2*n) (lo : 2 ≤ j) (hi : j < longLayer r) :
    (undoOwners s Z t j).2 * j ≤ 14*(n*r) := by
  rw [undoOwners_count]
  exact a.src.positive_volume_short bound dim lo hi

theorem Contacts.owner_work (a : Contacts h t j ps)
    (bound : N = 2*n+r) (dim : r ≤ 2*n) (lo : 2 ≤ j) (hi : j < longLayer r) :
    (undoOwners s Z t j).2 ≤ 128*(n*r) := by
  have le := a.owner_work_times bound dim lo hi
  have := Nat.mul_le_mul_left (undoOwners s Z t j).2 lo
  omega

end UMP.HI.PhaseLink.Reduced
