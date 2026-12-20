import UMP.AugmentSpan

/-!
# Reusing the actual singleton columns

For *every* completed basis at the start of a shortest gain, one can
delete two of its own singleton columns to complete the new selection.
The proof covers any larger independent selection spanning the old one.
-/

namespace UMP.Augment
open Module Finset Submodule
noncomputable section
open scoped Classical

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s t : Selection n} {Z W : Finset (Fin r)}

def basisLabels (s : Selection n) (Z : Finset (Fin r)) :=
  (pairSet s).disjSum Z

def basisColumn (A : PairMatrix F r n) : ((Fin n × Bool) ⊕ Fin r) → (Fin r → F) :=
  Sum.elim (col A) (fun i => Pi.single i 1)

def labelEquiv (s : Selection n) (Z : Finset (Fin r)) :
    (↥s × Bool) ⊕ ↥Z ≃ ↥(basisLabels s Z) := by
  let e : (↥s × Bool) ⊕ ↥Z → ↥(basisLabels s Z) := Sum.elim
    (fun i => ⟨Sum.inl (i.1.val,i.2),inl_mem_disjSum.mpr (mem_pairSet.mpr i.1.property)⟩)
    (fun j => ⟨Sum.inr j.val,inr_mem_disjSum.mpr j.property⟩)
  apply Equiv.ofBijective e
  constructor
  · rintro (⟨⟨i,hi⟩,b⟩ | ⟨j,hj⟩) (⟨⟨i',hi'⟩,b'⟩ | ⟨j',hj'⟩) h <;> have he := congrArg Subtype.val h <;> simp [e] at he ⊢ <;> exact he
  · rintro ⟨(p|i),h⟩
    · exact ⟨Sum.inl (⟨p.1,mem_pairSet.mp (inl_mem_disjSum.mp h)⟩,p.2),rfl⟩
    · exact ⟨Sum.inr ⟨i,inr_mem_disjSum.mp h⟩,rfl⟩

theorem augmented_linearIndependent_iff :
    LinearIndependent F (augmentedColumns A s Z) ↔ LinearIndepOn F (basisColumn A) (basisLabels s Z) := by
  let f := fun i : ↥(basisLabels s Z) => basisColumn A i.val
  have he : augmentedColumns A s Z = f ∘ labelEquiv s Z := by
    funext i
    cases i <;> rfl
  rw [he, linearIndependent_equiv]
  rfl

theorem real_independent (ht : Independent A t) :
    LinearIndepOn F (basisColumn A) (basisLabels t (∅ : Finset (Fin r))) := by
  rw [← augmented_linearIndependent_iff]
  let e : (↥t × Bool) ⊕ ↥(∅ : Finset (Fin r)) → ↥t × Bool := Sum.elim id isEmptyElim
  have hi : Function.Injective e := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl h
    · exact isEmptyElim j'
    · exact isEmptyElim j
    · exact isEmptyElim j
  have he : augmentedColumns A t ∅ = columns A t ∘ e := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact isEmptyElim j
  rw [he]
  exact LinearIndependent.comp ht e hi

theorem span_labels (A : PairMatrix F r n) (t : Selection n) (Z : Finset (Fin r)) :
    span F (Set.range (columns A t)) ≤ span F (basisColumn A '' (basisLabels t Z :
      Set ((Fin n × Bool) ⊕ Fin r))) := by
  rw [← image_pairSet]
  apply span_mono
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨Sum.inl p, inl_mem_disjSum.mpr hp, rfl⟩


theorem span_enlarge {E : Finset ((Fin n × Bool) ⊕ Fin r)}
    (hspan : span F (Set.range (columns A s)) ≤ span F (Set.range (columns A t)))
    (hsp : span F (basisColumn A '' E) =
      span F (basisColumn A '' (basisLabels t Z : Set ((Fin n × Bool) ⊕ Fin r)))) :
    span F (Set.range (augmentedColumns A s Z)) ≤ span F (basisColumn A '' E) := by
  rw [hsp]
  apply span_le.mpr
  rintro _ ⟨(p|j),rfl⟩
  · change columns A s p ∈ _
    exact span_labels A t Z (hspan (subset_span (Set.mem_range_self p)))
  · exact subset_span ⟨Sum.inr j.val,inr_mem_disjSum.mpr j.property,rfl⟩

theorem extend_target (ht : Independent A t) (Z : Finset (Fin r)) :
    ∃ W ⊆ Z, LinearIndepOn F (basisColumn A) (basisLabels t W) ∧
    span F (basisColumn A '' (basisLabels t W : Set ((Fin n × Bool) ⊕ Fin r))) =
    span F (basisColumn A '' (basisLabels t Z : Set ((Fin n × Bool) ⊕ Fin r))) := by
  have hsub : basisLabels t (∅ : Finset (Fin r)) ⊆ basisLabels t Z := by
    rintro (i|i) h
    · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp h)
    · exact (notMem_empty _ (inr_mem_disjSum.mp h)).elim
  obtain ⟨E,hmin,hmax,hE,hsp⟩ := extend_finset (ι := (Fin n × Bool) ⊕ Fin r) (F := F) (V := Fin r → F) (f := basisColumn A) (real_independent ht) hsub
  have h₁ : pairSet t ⊆ E.toLeft := (disjSum_subset.mp hmin).1
  have h₂ : E.toLeft ⊆ pairSet t ∧ E.toRight ⊆ Z := subset_disjSum.mp hmax
  have he : basisLabels t E.toRight = E :=
    disjSum_eq_iff.mpr ⟨Subset.antisymm h₁ h₂.1,rfl⟩
  refine ⟨E.toRight,h₂.2,?_,?_⟩
  · rw [he]
    exact hE
  · rw [he]
    exact hsp

/-- Extend the new real columns from the *old* stock of unit columns. -/
theorem retain_singletons (hs : Completed A s Z) (ht : Independent A t)
    (hspan : span F (Set.range (columns A s)) ≤ span F (Set.range (columns A t))) :
    ∃ W ⊆ Z, Completed A t W := by
  obtain ⟨W,hW,hE,hsp⟩ := extend_target ht Z
  have hi := augmented_linearIndependent_iff.mpr hE
  refine ⟨W,hW,hi,?_⟩
  have hlo := Submodule.finrank_mono (span_enlarge hspan hsp)
  rw [finrank_span_eq_card hs.1, span_card hE, basisLabels, card_disjSum, pairSet_card] at hlo
  have hhi := hi.fintype_card_le_finrank
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, finrank_pi, Fintype.card_fin] at hlo hhi
  have := hs.2
  omega

/-- Each accepted shortest gain consumes exactly two still available
singleton labels. -/
theorem shortest_completed (hs : Completed A s Z) (ht : Shortest A s t) :
    ∃ W ⊆ Z, Completed A t W ∧ (Z \ W).card = 2 := by
  obtain ⟨W,hw,hc⟩ := retain_singletons hs ht.1.1 (shortest_span hs.independent ht)
  refine ⟨W,hw,hc,?_⟩
  rw [card_sdiff_of_subset hw]
  have := hs.2
  have := ht.1.2
  have := hc.2
  omega

end
end UMP.Augment
