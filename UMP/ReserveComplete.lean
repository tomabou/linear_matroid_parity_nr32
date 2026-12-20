import UMP.ReservePool

/-!
# All required labels can be replaced simultaneously

Minimize the number of chosen labels outside the representative pool.
A single exchange preserves the cardinality and all retired-label
restrictions, while strictly decreasing that number.
-/

namespace UMP.Reserve
open Dictionary Augment Cover Finset Candidates Module Submodule

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s x u y : Selection n} {Z : Finset (Fin r)}

theorem replace_all (h : Completed A s Z) (hx : x ⊆ s) (hb : Three.Blocked A s)
    (hu : ∀ i ∈ u, i ∉ s) (hy : y ⊆ u) (hc : y.card = x.card+1)
    (hi : Independent A ((s \ x) ∪ y)) :
    ∃ z ⊆ pool (fundamental h) hx u, z.card = x.card+1 ∧ Independent A ((s \ x) ∪ z) := by
  classical
  let P := pool (fundamental h) hx u
  let C := u.powerset.filter (fun z => z.card = x.card+1 ∧ Independent A ((s \ x) ∪ z))
  have ne : C.Nonempty := ⟨y,mem_filter.mpr ⟨mem_powerset.mpr hy,hc,hi⟩⟩
  obtain ⟨z,hz,hmin⟩ := C.exists_min_image (fun z => (z \ P).card) ne
  obtain ⟨hzs,hzc,hzi⟩ := mem_filter.mp hz
  have hzsub := mem_powerset.mp hzs
  refine ⟨z,?_,hzc,hzi⟩
  intro j hj
  by_contra out
  let t := (s \ x) ∪ z.erase j
  have hj' : j ∉ t := by
    simp only [t,mem_union,mem_sdiff,mem_erase]
    have := hu j (hzsub hj)
    tauto
  have hcard : (z.erase j).card = x.card := by
    have := card_erase_add_one hj
    omega
  have ht : t.card ≤ (s \ x).card + x.card :=
    (card_union_le _ _).trans (by rw [hcard])
  have hind : Independent A (insert j t) := by
    rw [show insert j t = (s \ x) ∪ z by rw [← insert_erase hj]; ext i; simp [t]; tauto]
    exact hzi
  obtain ⟨i,hip,hit,hii⟩ :=
    choose_swap h hx hb (t := t) subset_union_left ht hu (hzsub hj) hj' hind
  have hin : i ∉ z.erase j := fun he => hit (mem_union_right _ he)
  have hnew : insert i (z.erase j) ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (pool_sub _ _ _ hip)
      ((erase_subset _ _).trans hzsub)),?_,?_⟩
    · rw [card_insert_of_notMem hin,hcard]
    · rw [show (s \ x) ∪ insert i (z.erase j) = insert i t by ext; simp [t]]
      exact hii
  have he : insert i (z.erase j) \ P = (z \ P).erase j := by
    have hp : i ∈ P := hip
    ext l
    by_cases hl : l = i
    · subst l; simp [hp]
    · simp [mem_sdiff,hl,and_assoc]
  have less := card_erase_lt_of_mem (mem_sdiff.mpr ⟨hj,out⟩)
  have hbest := hmin _ hnew
  rw [he] at hbest
  exact less.not_ge hbest

end UMP.Reserve
