import UMP.HIHorizonDrop
import UMP.ReservePersistent

/-! # An exact-distance endpoint admits a whole chain of shortest gains

The first step lies in the interval between the start and the endpoint.
Its support is therefore disjoint from all still needed changes.
-/

namespace UMP.HI.Horizon
open Finset Layers
open scoped symmDiff
variable {F : Type} [Field F] {r n a k : ℕ} {s t : Selection n}
    {A : PairMatrix F r n}

private theorem first_step (rd : Ready A a s) (ht : Independent A t)
    (hc : t.card = s.card + (k+1)) (hd : distance s t = (k+1)*(2*a+1)) :
    ∃ v, Gain A s v ∧ distance s v = 2*a+1 ∧ s ∩ t ⊆ v ∧ v ⊆ s ∪ t := by
  by_cases sub : s ⊆ t
  · obtain ⟨i,hi,no⟩ := exists_mem_notMem_of_card_lt_card (show s.card < t.card by omega)
    have g : Gain A s (insert i s) :=
      ⟨ht.subset (insert_subset hi sub),card_insert_of_notMem no⟩
    have one : distance s (insert i s) = 1 := by
      rw [g.length,sdiff_eq_empty_iff_subset.mpr (subset_insert i s)]
      simp
    have lb := rd.2 _ g
    exact ⟨_,g,by omega,inter_subset_left.trans (subset_insert _ _),
      insert_subset (mem_union_right _ hi) subset_union_left⟩
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp sub)
    obtain ⟨v,g,len,_,keep,inside⟩ := first_drop rd ht hc hd hj
    exact ⟨v,g,len,keep,inside⟩

theorem chain_iff (rd : Ready A a s) :
    (∃ l : List (Selection n), l.length = k ∧ Bulk.Chain A a s l t) ↔
      Independent A t ∧ t.card = s.card+k ∧ distance s t = k*(2*a+1) := by
  constructor
  · rintro ⟨l,rfl,h⟩
    exact ⟨h.segment.ready.1,h.segment.count,h.distance_eq⟩
  rintro ⟨ht,hc,hd⟩
  induction k generalizing s with
  | zero =>
    have eq : s = t := by
      simp only [distance,Nat.zero_mul,Nat.add_eq_zero_iff,card_eq_zero,
        sdiff_eq_empty_iff_subset] at hd
      exact Subset.antisymm hd.1 hd.2
    subst t
    exact ⟨[],rfl,.nil rd⟩
  | succ k ih =>
    obtain ⟨v,g,len,keep,inside⟩ := first_step rd ht hc hd
    have dis : (s ∆ v) ∩ (v ∆ t) = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      rw [disjoint_left]
      intro i x y
      have both : i ∈ s ∩ t → i ∈ v := fun hi => keep hi
      have either : i ∈ v → i ∈ s ∪ t := fun hi => inside hi
      simp only [Finset.symmDiff_def,mem_union,mem_inter,mem_sdiff] at x y both either
      tauto
    have tri := distance_triangle_exact s v t
    rw [dis,card_empty,Nat.mul_zero,Nat.add_zero,len,hd,Nat.succ_mul] at tri
    have cv := g.2
    obtain ⟨l,eq,tail⟩ := ih (UMP.Reserve.next_ready rd g len) (by omega) (by omega)
    exact ⟨v :: l,by rw [List.length_cons,eq],.step rd g len tail⟩

end UMP.HI.Horizon
