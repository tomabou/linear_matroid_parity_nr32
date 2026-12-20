import UMP.AugmentGain

/-!
# Comparing two real input solutions by signed subdivision

The comparison chart is built in the span of the larger solution. No
assumption is made about a path oracle or about the existence of a
decomposition of a basis exchange.
-/

namespace UMP.Augment

open Equiv Finset Module
noncomputable section
open scoped Classical

variable {F : Type} [Field F] {r n : ℕ} {s t : Selection n} {A : PairMatrix F r n}
    {d : ℕ}

section

variable {D : Type} [Fintype D] [DecidableEq D]
    {T : Submodule F (Fin r → F)} {B : Basis (Rows s D) F T}
    {v : Rows s D → T} {e : Rows s D ≃ Ends t}

/-- Lifting one subminor does not require any of the other subminors to
remain invertible after this particular exchange. -/
theorem piece_gain
    (hB : ∀ p, (B (Sum.inl p)).val = columns A s p)
    (hv : ∀ i, (v i).val = columns A t (e i))
    {σ : Perm (Rows s D)} {U : Finset (Rows s D)}
    (hp : Piece (mate s D) (mateVia e) (chart B v) σ U) :
    ∃ u, Gain A s u ∧ distance s u + 1 = 2 * (takePairs t (incoming e σ) U \ s).card := by
  obtain ⟨ho,hn,hs,hm⟩ := hp
  have hi := (exchange_iff B v σ U).mpr hm
  have hX := hi.map' T.subtype (LinearMap.ker_eq_bot.mpr T.injective_subtype)
  apply selected_gain ho hn hs hX
  · intro p h
    simp only [Function.comp_apply, exchange, ite_eq_right h, Submodule.subtype_apply, hB]
  · intro p h
    change σ (e.symm p) ∈ U at h
    simp only [Function.comp_apply, exchange, ite_eq_left h, Submodule.subtype_apply, hv,
      incoming, trans_apply, inv_app, apply_symm_apply]

omit [DecidableEq D] in
include e in
theorem rows_card :
    2 * s.card + Fintype.card D = 2 * t.card := by
  simpa only [Rows, Ends, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, Nat.mul_comm _ 2] using Fintype.card_congr e

theorem comparison_in_chart
    (hB : ∀ p, (B (Sum.inl p)).val = columns A s p)
    (hv : ∀ i, (v i).val = columns A t (e i))
    (hli : LinearIndependent F v) (hle : s.card ≤ t.card)
    (hshort : ∀ u, Gain A s u → d ≤ distance s u) :
    (t.card - s.card) * d ≤ distance s t := by
  have hM := (chart_det_iff B v).mpr hli
  obtain ⟨σ,P,hp,hd,_,hcount,_⟩ := subdivision
    (mate_inv s D) (mateVia_inv e) (mateVia_free e) hM
  rw [singles_card] at hcount
  have hrows := rows_card (e := e)
  have hnum : P.card = t.card - s.card := by omega
  let added := fun U => takePairs t (incoming e σ) U \ s
  have hbound (U) (hU : U ∈ P) : d+1 ≤ 2 * (added U).card := by
    obtain ⟨u,hu,he⟩ := piece_gain hB hv (hp _ hU)
    exact le_trans (Nat.add_le_add_right (hshort u hu) 1) he.le
  have hadd : (P : Set (Finset (Rows s D))).PairwiseDisjoint added := by
    intro U hU V hV hne
    exact (take_disjoint _ _ (hd hU hV hne)).mono sdiff_subset sdiff_subset
  have hsub : P.biUnion added ⊆ t \ s := by
    intro j hj
    obtain ⟨U,_,hj'⟩ := mem_biUnion.mp hj
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj'
    exact mem_sdiff.mpr ⟨take_subset t (incoming e σ) U h₁, h₂⟩
  have hsum : P.card * (d+1) ≤ 2 * (t \ s).card := by
    calc
      P.card * (d+1) = ∑ _U ∈ P, (d+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ U ∈ P, 2 * (added U).card := sum_le_sum hbound
      _ = 2 * (P.biUnion added).card := by rw [card_biUnion hadd, Finset.mul_sum]
      _ ≤ 2 * (t \ s).card := Nat.mul_le_mul_left _ (card_le_card hsub)
  rw [hnum, Nat.mul_add, Nat.mul_one] at hsum
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h₂
  unfold distance
  omega

end

/-- The packed comparison inequality in the span of the larger solution.
The lower bound d need only apply to true cardinality-one gains. -/
theorem comparison_bound
    (hs : Independent A s) (ht : Independent A t) (hle : s.card ≤ t.card)
    (hspan : Submodule.span F (Set.range (columns A s)) ≤
      Submodule.span F (Set.range (columns A t)))
    (hshort : ∀ u, Gain A s u → d ≤ distance s u) :
    (t.card - s.card) * d ≤ distance s t := by
  let T := Submodule.span F (Set.range (columns A t))
  have hmem : ∀ p, columns A s p ∈ T :=
    fun p => hspan (Submodule.subset_span (Set.mem_range_self p))
  let h := LinearIndependent.codRestrict hs T hmem
  let D := ↥(Basis.sumExtendIndex h)
  let B : Basis (Rows s D) F T := Basis.sumExtend h
  let C : Basis (Ends t) F T := Basis.span ht
  let e : Rows s D ≃ Ends t := B.indexEquiv C
  let : Fintype D := Fintype.ofInjective (e ∘ Sum.inr)
    (e.injective.comp Sum.inr_injective)
  have hB : ∀ p, (B (Sum.inl p)).val = columns A s p := by
    intro p
    rw [show B = Basis.sumExtend h from rfl, sumExtend_inl]
    rfl
  let v := C ∘ e
  have hv : ∀ i, (v i).val = columns A t (e i) := by
    intro i
    change ((Basis.span ht) (e i)).val = _
    exact congrArg Subtype.val (Basis.span_apply (v := columns A t) ht (e i))
  exact comparison_in_chart hB hv (C.linearIndependent.comp e e.injective) hle hshort

end
end UMP.Augment
