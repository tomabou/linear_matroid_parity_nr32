import UMP.HIContactTerm

/-!
# The shortest alternating obstruction to a contact

A vanishing determinant and a nonzero term force a second term.
Take a minimal nonempty set with a non-loop outgoing edge at each index,
relative to the first term. Deleting an index forces some other index
to have it as its sole successor. These forced predecessors form a
permutation. This gives a single induced alternating cycle, even over
a field where several terms of the determinant cancel.
-/

namespace UMP.Frozen.Selection
open Finset
variable {ι V F : Type*} [Fintype ι] [DecidableEq ι]

/-- Every vertex in the set has a successor in the set. -/
def Fed (R : ι → ι → Prop) (U : Finset ι) : Prop :=
  ∀ i ∈ U, ∃ j ∈ U, R i j

omit [Fintype ι] [DecidableEq ι] in
private theorem predecessor {R : ι → ι → Prop} (irr : ∀ i, ¬ R i i)
    {U : Finset ι} (h : Fed R U)
    (least : ∀ W ⊆ U, W.Nonempty → Fed R W → W = U) (j : ι) (hj : j ∈ U) :
    ∃ i ∈ U, R i j ∧ ∀ z ∈ U, R i z → z = j := by
  classical
  obtain ⟨w, hw, edge⟩ := h _ hj
  have wf : w ∈ U.erase j := mem_erase.mpr ⟨fun eq => irr j (eq ▸ edge), hw⟩
  have bad : ¬ Fed R (U.erase j) := fun ok =>
    (ne_of_lt (card_erase_lt_of_mem hj)) (congrArg card
      (least _ (erase_subset _ _) ⟨w, wf⟩ ok))
  unfold Fed at bad
  push Not at bad
  obtain ⟨i, hi, only⟩ := bad
  have mem := (mem_erase.mp hi).2
  have one : ∀ z ∈ U, R i z → z = j := by
    intro z hz he
    by_contra ne
    exact only z (mem_erase.mpr ⟨ne,hz⟩) he
  obtain ⟨u, hu, hu'⟩ := h i mem
  exact ⟨i, mem, (one u hu hu') ▸ hu', one⟩

omit [DecidableEq ι] in
private theorem directed_cycle {R : ι → ι → Prop} (irr : ∀ i, ¬ R i i)
    {T : Finset ι} (ne : T.Nonempty) (feed : Fed R T) :
    ∃ (U : Finset ι) (p : Equiv.Perm ι), U.Nonempty ∧ U ⊆ T ∧
      (∀ W ⊆ U, W.Nonempty → Fed R W → W = U) ∧
      (∀ i ∉ U, p i = i) ∧
      ∀ i ∈ U, p i ∈ U ∧ R i (p i) ∧ ∀ j ∈ U, R i j → j = p i := by
  classical
  let C := T.powerset.filter fun U => U.Nonempty ∧ Fed R U
  have ok : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,feed⟩
  obtain ⟨U, hu, minU⟩ := C.exists_min_image card ⟨T,ok⟩
  obtain ⟨su, pos, h⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp su
  have least : ∀ W ⊆ U, W.Nonempty → Fed R W → W = U := by
    intro W s w f
    exact eq_of_subset_of_card_le s
      (minU W (mem_filter.mpr ⟨mem_powerset.mpr (s.trans sub),w,f⟩))
  have total (j : ι) : ∃ i, (j ∉ U → i = j) ∧
      (j ∈ U → i ∈ U ∧ R i j ∧ ∀ z ∈ U, R i z → z = j) := by
    by_cases hj : j ∈ U
    · obtain ⟨i, hi, prop⟩ := predecessor irr h least j hj
      exact ⟨i, fun no => (no hj).elim, fun _ => ⟨hi, prop⟩⟩
    · exact ⟨j, fun _ => rfl, fun m => (hj m).elim⟩
  choose f hf using total
  have iffU (j : ι) : f j ∈ U ↔ j ∈ U := by
    by_cases hj : j ∈ U
    · exact ⟨fun _ => hj, fun _ => ((hf j).2 hj).1⟩
    · rw [(hf j).1 hj]
  have inj : Function.Injective f := by
    intro i j eq
    have ij : i ∈ U ↔ j ∈ U := by rw [← iffU i, eq, iffU]
    by_cases hi : i ∈ U
    · have hj := ij.mp hi
      exact (((hf j).2 hj).2.2 i hi (eq ▸ ((hf i).2 hi).2.1))
    · exact ((hf i).1 hi).symm.trans (eq.trans ((hf j).1 (mt ij.mpr hi)))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨U,e.symm,pos,sub,least,?_,?_⟩
  · intro i hi
    exact e.symm_apply_eq.mpr ((hf i).1 hi).symm
  · intro i hi
    have eq : f (e.symm i) = i := e.apply_symm_apply i
    have inside := (iffU (e.symm i)).mp (eq.symm ▸ hi)
    have he := (hf _).2 inside
    rw [eq] at he
    exact ⟨inside,he.2⟩

variable [DecidableEq V] [Field F] {L : Selection V ι} {A : V → V → F}

def Link (L : Selection V ι) (A : V → V → F) (σ : Equiv.Perm ι) (i j : ι) :=
  i ≠ j ∧ A (L.row (σ j)) (L.col i) ≠ 0

/-- On the changed columns, there are exactly the two indicated entries per
column. No proper nonempty subset supports even a directed cycle. -/
structure Circuit (L : Selection V ι) (A : V → V → F) (σ τ : Equiv.Perm ι)
    (U : Finset ι) : Prop where
  nonempty : U.Nonempty
  fixed : ∀ i ∉ U, τ i = σ i
  moves : ∀ i ∈ U, τ i ≠ σ i
  inside : ∀ i ∈ U, ∃ j ∈ U, τ i = σ j
  induced : ∀ i ∈ U, ∀ j ∈ U, A (L.row (σ j)) (L.col i) ≠ 0 → j = i ∨ τ i = σ j
  minimal : ∀ W ⊆ U, W.Nonempty → Fed (L.Link A σ) W → W = U

theorem circuit_of_zero {σ : Equiv.Perm ι} (term : L.term A σ ≠ 0)
    (zero : (L.minor A).det = 0) :
    ∃ (τ : Equiv.Perm ι) (U : Finset ι), L.term A τ ≠ 0 ∧ L.Circuit A σ τ U := by
  classical
  have alt : ∃ ρ : Equiv.Perm ι, ρ ≠ σ ∧ L.term A ρ ≠ 0 := by
    by_contra! no
    rw [L.det_sum, sum_eq_single_of_mem σ (mem_univ _) (fun i _ h => no i h)] at zero
    exact term zero
  obtain ⟨ρ, ne, product⟩ := alt
  let T := univ.filter fun i => ρ i ≠ σ i
  have pos : T.Nonempty := by
    by_contra hn
    exact ne (Equiv.ext fun i => by
      by_contra n
      exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩)
  have feed : Fed (L.Link A σ) T := by
    intro i hi
    obtain ⟨j, eq⟩ := σ.surjective (ρ i)
    have ij : i ≠ j := fun e => (mem_filter.mp hi).2 (eq ▸ congrArg σ e.symm)
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,fun h =>
      ij (ρ.injective (eq.symm.trans h.symm))⟩,ij,?_⟩
    rw [eq]
    exact L.term_nonzero product (e := L.edge ρ i) (mem_image_of_mem _ (mem_univ i))
  obtain ⟨U,p,neU,_,least,out,step⟩ :=
    directed_cycle (R := L.Link A σ) (fun _ h => h.1 rfl) pos feed
  let τ := p.trans σ
  refine ⟨τ,U,term_of_entries ?_,neU,?_,?_,?_,?_,least⟩
  · intro i
    by_cases h : i ∈ U
    · exact (step i h).2.1.2
    · change A (L.row (σ (p i))) (L.col i) ≠ 0
      rw [out i h]
      exact L.term_nonzero term (e := L.edge σ i) (mem_image_of_mem _ (mem_univ i))
  · exact fun i hi => congrArg σ (out i hi)
  · exact fun i hi e => (step i hi).2.1.1 (σ.injective e).symm
  · exact fun i hi => ⟨p i,(step i hi).1,rfl⟩
  · intro i hi j hj edge
    by_cases e : j = i
    · exact .inl e
    · exact .inr (congrArg σ ((step i hi).2.2 j hj ⟨Ne.symm e,edge⟩).symm)

end UMP.Frozen.Selection
