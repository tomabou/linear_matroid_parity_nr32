import UMP.AugmentLabels

/-!
# Realising the determinant pieces as gains on the input matrix
-/

namespace UMP.Augment
open Equiv Finset Module
noncomputable section
open scoped Classical

variable {F : Type} [Field F] {r n : ℕ} {s t : Selection n} {A : PairMatrix F r n}

theorem join_independent {b c : Selection n}
    (h : LinearIndependent F (Sum.elim (columns A b) (columns A c))) :
    Independent A (b ∪ c) ∧ Disjoint b c := by
  let p : Ends (b ∪ c) → Ends b ⊕ Ends c := fun i =>
    if hi : i.1.val ∈ b then Sum.inl (⟨i.1.val,hi⟩,i.2)
    else Sum.inr (⟨i.1.val,(mem_union.mp i.1.property).resolve_left hi⟩,i.2)
  have hp : Function.Injective p := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ hxy
    by_cases hb : x ∈ b <;> by_cases hc : y ∈ b <;> simp [p,hb,hc] at hxy ⊢ <;> exact hxy
  have he : columns A (b ∪ c) = Sum.elim (columns A b) (columns A c) ∘ p := by
    funext i
    by_cases hi : i.1.val ∈ b <;> simp [p,hi] <;> rfl
  constructor
  · unfold Independent
    rw [he]
    exact h.comp p hp
  · refine disjoint_left.mpr fun i hi hj => ?_
    have heq := h.injective (a₁ := Sum.inl (⟨i,hi⟩,false)) (a₂ := Sum.inr (⟨i,hj⟩,false)) rfl
    contradiction

section

variable {D : Type} [DecidableEq D] {U : Finset (Rows s D)}
    {e : Rows s D ≃ Ends t} {σ : Perm (Rows s D)}

theorem selected_independent (ho : Closed (mate s D) U) (hn : Closed (carry σ (mateVia e)) U)
    {X : Rows s D → Fin r → F} (hX : LinearIndependent F X)
    (hold : ∀ p : Ends s, Sum.inl p ∉ U → X (.inl p) = columns A s p)
    (hnew : ∀ p : Ends t, incoming e σ p ∈ U → X (incoming e σ p) = columns A t p) :
    let b := s \ takePairs s Sum.inl U
    let c := takePairs t (incoming e σ) U
    Independent A (b ∪ c) ∧ Disjoint b c := by
  let b := s \ takePairs s Sum.inl U
  let c := takePairs t (incoming e σ) U
  let f : Ends b → Ends s := fun p => (⟨p.1.val,(mem_sdiff.mp p.1.property).1⟩,p.2)
  let g : Ends c → Ends t := fun p => (⟨p.1.val,take_subset _ _ _ p.1.property⟩,p.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ he
    simpa [f] using he
  have hg : Function.Injective g := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ he
    simpa [g] using he
  have hf' (i : Ends b) : Sum.inl (f i) ∉ U :=
    fun h => (mem_sdiff.mp i.1.property).2 ((mem_take (old_closed ho) (f i)).mpr h)
  have hg' (i : Ends c) : incoming e σ (g i) ∈ U :=
    (mem_take (new_closed hn) (g i)).mp i.1.property
  let u : Ends b ⊕ Ends c → Rows s D :=
    Sum.elim (Sum.inl ∘ f) (incoming e σ ∘ g)
  have hu : Function.Injective u := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hf (Sum.inl.inj h))
    · exact (hf' i (show u (.inl i) ∈ U from h.symm ▸ (show u (.inr j) ∈ U from hg' j))).elim
    · exact (hf' j (show u (.inl j) ∈ U from h ▸ (show u (.inr i) ∈ U from hg' i))).elim
    · exact congrArg Sum.inr (hg ((incoming e σ).injective h))
  have he : Sum.elim (columns A b) (columns A c) = X ∘ u := by
    funext i
    cases i with
    | inl p => exact (hold (f p) (hf' p)).symm
    | inr p => exact (hnew (g p) (hg' p)).symm
  apply join_independent
  rw [he]
  exact hX.comp u hu

/-- Old common labels may enter the block, but only labels outside s
raise the cardinality of the incoming set s ∪ u. -/
theorem selected_gain (ho : Closed (mate s D) U) (hn : Closed (carry σ (mateVia e)) U)
    (hs : (U.filter fun i => mate s D i = i).card = 2)
    {X : Rows s D → Fin r → F} (hX : LinearIndependent F X)
    (hold : ∀ p : Ends s, Sum.inl p ∉ U → X (.inl p) = columns A s p)
    (hnew : ∀ p : Ends t, incoming e σ p ∈ U → X (incoming e σ p) = columns A t p) :
    ∃ u, Gain A s u ∧ distance s u + 1 = 2 * (takePairs t (incoming e σ) U \ s).card := by
  let removed := takePairs s Sum.inl U
  let added := takePairs t (incoming e σ) U
  let u := (s \ removed) ∪ added
  obtain ⟨hi,hd⟩ := selected_independent ho hn hX hold hnew
  have hr : removed ⊆ s := take_subset _ _ _
  have hr' := card_le_card hr
  have hrc : 2 * removed.card + 2 = U.card := old_card ho hs
  have hac : 2 * added.card = U.card := new_card hn
  have hu : u.card = s.card + 1 := by
    have hd' : Disjoint (s \ removed) added := hd
    unfold u
    rw [card_union_of_disjoint hd', card_sdiff_of_subset hr]
    omega
  refine ⟨u,⟨hi,hu⟩,?_⟩
  have hdiff : u \ s = added \ s := by
    ext i
    simp only [u, mem_sdiff, mem_union]
    tauto
  have a := card_sdiff_add_card_inter s u
  have b := card_sdiff_add_card_inter u s
  rw [inter_comm u s, hdiff] at b
  rw [distance, hdiff]
  change (s \ u).card + (added \ s).card + 1 = 2 * (added \ s).card
  omega

end

end
end UMP.Augment
