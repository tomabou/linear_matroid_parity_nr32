import UMP.Cover

/-!
# A general upper bound with odd blocks

Quotient by any subspace U and cover the pair labels by finitely many
blocks. An upper bound is dim U plus the sum, over the blocks, of half
the projected rank rounded down *within each block*. Overlapping covers
work as well. No minimax theorem or hypothesis on the characteristic
of the field is needed for this direction.
-/

namespace UMP.Cover
open Finset Module Submodule
noncomputable section

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s t u : Selection n}

def space (A : PairMatrix F r n) (s : Selection n) : Submodule F (Fin r → F) :=
  Submodule.span F (Set.range (columns A s))

theorem space_mono (A : PairMatrix F r n) (hs : s ⊆ t) :
    space A s ≤ space A t := by
  apply Submodule.span_mono
  rintro _ ⟨⟨j,b⟩,rfl⟩
  exact ⟨(⟨j.val,hs j.property⟩,b),rfl⟩

theorem space_union (A : PairMatrix F r n) (s t : Selection n) :
    space A (s ∪ t) = space A s ⊔ space A t := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (space_mono A subset_union_left) (space_mono A subset_union_right))
  rintro _ ⟨⟨j,b⟩,rfl⟩
  rcases mem_union.mp j.property with hj|hj
  · exact mem_sup_left (subset_span ⟨(⟨j.val,hj⟩,b),rfl⟩)
  · exact mem_sup_right (subset_span ⟨(⟨j.val,hj⟩,b),rfl⟩)

theorem space_rank (hs : Independent A s) :
    finrank F (space A s) = 2*s.card := by
  have h := finrank_span_eq_card hs
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] at h
  exact h

def projected (A : PairMatrix F r n) (U : Submodule F (Fin r → F)) (s : Selection n) : ℕ :=
  finrank F ↥(space A s ⊔ U) - finrank F U

def lost (A : PairMatrix F r n) (U : Submodule F (Fin r → F)) (s : Selection n) : ℕ :=
  finrank F ↥(space A s ⊓ U)

theorem projected_mono (A : PairMatrix F r n) (U : Submodule F (Fin r → F)) (hst : s ⊆ t) :
    projected A U s ≤ projected A U t :=
  Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup (space_mono A hst) (le_refl U))) _

theorem rank_split (A : PairMatrix F r n) (U : Submodule F (Fin r → F)) (s : Selection n) :
    projected A U s + lost A U s = finrank F (space A s) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (space A s) U
  have hm := Submodule.finrank_mono (show U ≤ space A s ⊔ U from le_sup_right)
  unfold projected lost
  omega

theorem local_bound (hs : Independent A s) (U : Submodule F (Fin r → F)) :
    s.card ≤ lost A U s + projected A U s / 2 := by
  have h := rank_split A U s
  rw [space_rank hs] at h
  omega

/-- Directions absorbed in U by disjoint selected subfamilies are
independent of one another. -/
theorem lost_add (hs : Independent A (s ∪ t)) (hd : Disjoint s t)
    (U : Submodule F (Fin r → F)) :
    lost A U s + lost A U t ≤ lost A U (s ∪ t) := by
  have hi := hs.subset (show s ⊆ s ∪ t from subset_union_left)
  have hj := hs.subset (show t ⊆ s ∪ t from subset_union_right)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (space A s) (space A t)
  rw [← space_union,space_rank hs,card_union_of_disjoint hd,space_rank hi,space_rank hj] at hr
  have hm := Submodule.finrank_mono (show (space A s ⊓ U) ⊓ (space A t ⊓ U) ≤
    space A s ⊓ space A t from inf_le_inf inf_le_left inf_le_left)
  have hn := Submodule.finrank_mono (show (space A s ⊓ U) ⊔ (space A t ⊓ U) ≤
      space A (s ∪ t) ⊓ U from sup_le
        (inf_le_inf (space_mono A subset_union_left) le_rfl)
        (inf_le_inf (space_mono A subset_union_right) le_rfl))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (space A s ⊓ U) (space A t ⊓ U)
  unfold lost
  omega

theorem cover_bound_aux {ι : Type*} (U : Submodule F (Fin r → F))
    (B : ι → Selection n) (I : Finset ι) (ht : Independent A t) (hc : t ⊆ I.biUnion B) :
    t.card ≤ lost A U t + ∑ i ∈ I, projected A U (B i) / 2 := by
  classical
  induction I using Finset.induction_on generalizing t with
  | empty =>
    have h : t = ∅ := by simpa using hc
    simp [h]
  | @insert i I hi ih =>
    have ht' := ht.subset (show t \ B i ⊆ t from sdiff_subset)
    have hsub : t \ B i ⊆ I.biUnion B := by
      rw [biUnion_insert] at hc
      intro x hx
      exact (mem_union.mp (hc (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    have hleft := ih ht' hsub
    have hright := local_bound (ht.subset (show t ∩ B i ⊆ t from inter_subset_left)) U
    have hm := projected_mono A U (show t ∩ B i ⊆ B i from inter_subset_right)
    have hd : Disjoint (t \ B i) (t ∩ B i) := Finset.disjoint_left.mpr
      fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
    have h := lost_add (show Independent A (t \ B i ∪ t ∩ B i) by
      rw [sdiff_union_inter]; exact ht) hd U
    rw [sdiff_union_inter] at h
    have := card_inter_add_card_sdiff t (B i)
    rw [sum_insert hi]
    omega

theorem cover_bound {ι : Type*} (U : Submodule F (Fin r → F))
    (B : ι → Selection n) (I : Finset ι) (hc : ∀ j, ∃ i ∈ I, j ∈ B i)
    (ht : Independent A t) :
    t.card ≤ finrank F U + ∑ i ∈ I, projected A U (B i) / 2 := by
  exact (cover_bound_aux U B I ht (fun j _ => mem_biUnion.mpr (hc j))).trans
    (Nat.add_le_add_right (Submodule.finrank_mono (show space A t ⊓ U ≤ U from inf_le_right)) _)

theorem cover_optimal {ι : Type*} (U : Submodule F (Fin r → F))
    (B : ι → Selection n) (I : Finset ι) (hc : ∀ j, ∃ i ∈ I, j ∈ B i)
    (hs : Independent A s) (cost : finrank F U + (∑ i ∈ I, projected A U (B i) / 2) ≤ s.card) :
    Optimal A s :=
  ⟨hs,fun _ ht => (cover_bound U B I hc ht).trans cost⟩

end
end UMP.Cover
