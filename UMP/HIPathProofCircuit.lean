import UMP.HIPathProofReference
import UMP.HIContactCycle

/-! # An alternating circuit must change an actual arm edge -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel

variable {V F ι : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype ι]
  [DecidableEq ι] {t : State V F} {p : List V} {base : V → Bool} {O : Set V}
  {A : V → V → F} {ps : List (Pivot V)} {σ τ : Equiv.Perm ι} {U : Finset ι}
  {L : Frozen.Selection V ι}

theorem reference_changes (log : Log O A t ps) (bi : Bipartite base t.A)
    (ref : ∀ i, ReferenceEdge t p (L.row (σ i)) (L.col i))
    (nz : L.term t.A σ ≠ 0) (nt : L.term t.A τ ≠ 0) (h : L.Circuit t.A σ τ U) :
    ∃ i ∈ U, L.row (σ i) ∈ p ∧ L.col i ∈ p ∧
      L.edge σ i ∉ t.dummy ∧ (L.edge σ i).swap ∉ t.dummy := by
  classical
  let D := U.image (L.row ∘ σ) ∪ U.image L.col
  have row (i) (hi : i ∈ U) : L.row (σ i) ∈ D := mem_union_left _ (mem_image_of_mem _ hi)
  have col (i) (hi : i ∈ U) : L.col i ∈ D := mem_union_right _ (mem_image_of_mem _ hi)
  have one (i) : Adj t.A (L.row (σ i)) (L.col i) :=
    .inl (L.term_nonzero nz (e := L.edge σ i) (mem_image_of_mem _ (mem_univ i)))
  have two (i) : Adj t.A (L.row (τ i)) (L.col i) :=
    .inl (L.term_nonzero nt (e := L.edge τ i) (mem_image_of_mem _ (mem_univ i)))
  have member (z : V) (hz : z ∈ D) : ∃ i ∈ U, z = L.row (σ i) ∨ z = L.col i := by
    rcases mem_union.mp hz with a|a
    · obtain ⟨i,m,rfl⟩ := mem_image.mp a
      exact ⟨i,m,.inl rfl⟩
    · obtain ⟨i,m,rfl⟩ := mem_image.mp a
      exact ⟨i,m,.inr rfl⟩
  have closed : Closed (pattern t.A) D D := by
    intro y _ x hx _
    obtain ⟨i,m,rfl|rfl⟩ := member x hx
    · by_cases ne : L.col i ≠ y
      · exact ⟨_,col i m,ne,pattern_iff.mpr (one i)⟩
      have eq := not_not.mp ne
      obtain ⟨j,e⟩ := τ.surjective (σ i)
      have mj : j ∈ U := by
        by_contra no
        have ji := σ.injective ((h.fixed _ no).symm.trans e)
        exact no (ji.symm ▸ m)
      have diff : L.col j ≠ y := fun he =>
        h.moves i m ((L.col_injective (he.trans eq.symm)) ▸ e)
      exact ⟨_,col j mj,diff,pattern_iff.mpr (e ▸ two j)⟩
    · by_cases ne : L.row (σ i) ≠ y
      · exact ⟨_,row i m,ne,pattern_iff.mpr (one i).symm⟩
      obtain ⟨j,mj,e⟩ := h.inside i m
      have diff : L.row (σ j) ≠ y := fun he =>
        h.moves i m (e.trans (L.row_injective (he.trans (not_not.mp ne).symm)))
      exact ⟨_,row j mj,diff,pattern_iff.mpr (e ▸ (two i).symm)⟩
  by_contra no
  let keep (q : Pivot V) := decide (tip q ∈ D ∧ bud q ∈ D)
  have cover (z : V) (hz : z ∈ D) :
      ∃ q ∈ ps.filter keep, z = tip q ∨ z = bud q := by
    obtain ⟨i,m,which⟩ := member z hz
    rcases ref i with path | ⟨_,_,dummy⟩
    · exact (no ⟨i,m,path⟩).elim
    rw [log.stored] at dummy
    rcases dummy with a|a
    · obtain ⟨q,mq,eq⟩ := mem_pairs.mp a
      rw [names_pair,Prod.mk.injEq] at eq
      refine ⟨q,List.mem_filter.mpr ⟨mq,decide_eq_true ?_⟩,by rw [eq.1,eq.2]; exact which⟩
      rw [eq.1,eq.2]
      exact ⟨row _ m,col _ m⟩
    · obtain ⟨q,mq,eq⟩ := mem_pairs.mp a
      rw [names_pair,Prod.mk.injEq] at eq
      refine ⟨q,List.mem_filter.mpr ⟨mq,decide_eq_true ?_⟩,by rw [eq.1,eq.2]; exact which.symm⟩
      rw [eq.1,eq.2]
      exact ⟨col _ m,row _ m⟩
  have empty : rest (pattern t.A) D D = ∅ := by
    apply peel_omitted bi (log.built.reverse.filtered keep) (empty_subset D)
    · exact fun q m => of_decide_eq_true (List.mem_filter.mp m).2
    · exact fun z hz => .inr (cover z hz)
    · simp
    · exact subset_empty.mp (rest_spec _ _ _).1
  obtain ⟨i,hi⟩ := h.nonempty
  have forced := (rest_spec _ _ _).2.2 _ (Subset.refl D) closed (row _ hi)
  rw [empty] at forced
  exact notMem_empty _ forced

end UMP.HI.Reverse
