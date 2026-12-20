import UMP.CoverPartition

/-!
# Mixed subspace and block certificates

Discard the pairs already hit by a subspace. For every other pair it
suffices to bound the span of both columns modulo the subspace using a
single block. Different blocks can share generators.
-/

namespace UMP.Cover
open Finset Module Submodule

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s t : Selection n} {U : Submodule F (Fin r → F)}

theorem hit_lost (ht : Independent A t) (hit : ∀ j ∈ t, Hits A U j) :
    t.card ≤ lost A U t := by
  apply bound (U := space A t ⊓ U) ht
  intro j hj
  obtain ⟨a,b,hn,he⟩ := hit j hj
  refine ⟨a,b,hn,?_,he⟩
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (subset_span ⟨(⟨j,hj⟩,false),rfl⟩)
  · exact Submodule.smul_mem _ _ (subset_span ⟨(⟨j,hj⟩,true),rfl⟩)

theorem mixed_bound {ι : Type*} (U : Submodule F (Fin r → F))
    (B : ι → Selection n) (I : Finset ι) (hc : ∀ j, Hits A U j ∨ ∃ i ∈ I, j ∈ B i)
    (ht : Independent A t) :
    t.card ≤ finrank F U + ∑ i ∈ I, projected A U (B i) / 2 := by
  let D := I.biUnion B
  have left := hit_lost (U := U) (ht.subset (show t \ D ⊆ t from sdiff_subset))
    (fun j hj => (hc j).resolve_right (fun h => (mem_sdiff.mp hj).2 (mem_biUnion.mpr h)))
  have right := cover_bound_aux U B I (ht.subset (show t ∩ D ⊆ t from inter_subset_left))
    inter_subset_right
  have hd : Disjoint (t \ D) (t ∩ D) := Finset.disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have h := lost_add (show Independent A (t \ D ∪ t ∩ D) by
    rw [sdiff_union_inter]; exact ht) hd U
  rw [sdiff_union_inter] at h
  have hm : lost A U t ≤ finrank F U :=
    Submodule.finrank_mono (show space A t ⊓ U ≤ U from inf_le_right)
  have := card_inter_add_card_sdiff t D
  omega

theorem blocks_bound {ι : Type*} (U : Submodule F (Fin r → F))
    (V : ι → Submodule F (Fin r → F)) (I : Finset ι)
    (hc : ∀ j, Hits A U j ∨ ∃ i ∈ I, ∀ b : Bool, (fun x => A x (j,b)) ∈ V i ⊔ U)
    (ht : Independent A t) :
    t.card ≤ finrank F U + ∑ i ∈ I, finrank F (V i) / 2 := by
  classical
  let B := fun i => univ.filter fun j => ∀ b : Bool, (fun x => A x (j,b)) ∈ V i ⊔ U
  have h (j) : Hits A U j ∨ ∃ i ∈ I, j ∈ B i := by simpa [B] using hc j
  apply (mixed_bound U B I h ht).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  have hs : space A (B i) ≤ V i ⊔ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,b⟩,rfl⟩
    exact (mem_filter.mp j.property).2 b
  have hm := Submodule.finrank_mono (show space A (B i) ⊔ U ≤ V i ⊔ U from sup_le hs le_sup_right)
  have := Submodule.finrank_sup_add_finrank_inf_eq (V i) U
  unfold projected
  omega

end UMP.Cover
