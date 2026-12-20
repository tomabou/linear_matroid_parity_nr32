import UMP.AugmentCompare
import UMP.ReserveContract
import UMP.Growth

/-!
# Equality in the distance comparison

After contracting the common pairs, the old sides of the determinant
pieces are disjoint. If the distance comparison is tight, their lower
bounds sum to the whole old side. In particular *every* disappearing
label lies in a shortest gain available before the first change.
-/

namespace UMP.Reserve
open Augment Equiv Finset Module
noncomputable section
open scoped Classical

variable {F : Type} [Field F] {r n a : ℕ} {s t : Selection n} {A : PairMatrix F r n}

def Drops (A : PairMatrix F r n) (s t : Selection n) (a : ℕ) :=
  ∀ j ∈ s, ∃ u, Gain A s u ∧ distance s u = 2*a+1 ∧ j ∉ u ∧ u ⊆ s ∪ t

section

variable {D : Type} [Fintype D] [DecidableEq D]
    {T : Submodule F (Fin r → F)} {B : Basis (Rows s D) F T}
    {v : Rows s D → T} {e : Rows s D ≃ Ends t}

theorem piece_drop
    (hB : ∀ p, (B (Sum.inl p)).val = columns A s p)
    (hv : ∀ i, (v i).val = columns A t (e i))
    {σ : Perm (Rows s D)} {U : Finset (Rows s D)}
    (hp : Piece (mate s D) (mateVia e) (chart B v) σ U)
    (hst : Disjoint s t) :
    ∃ u, Gain A s u ∧ s \ u = takePairs s Sum.inl U ∧ u ⊆ s ∪ t := by
  obtain ⟨ho,hn,hs,hm⟩ := hp
  have hi := (exchange_iff B v σ U).mpr hm
  have hX := hi.map' T.subtype (LinearMap.ker_eq_bot.mpr T.injective_subtype)
  let x := takePairs s Sum.inl U
  let y := takePairs t (incoming e σ) U
  obtain ⟨hi',hd⟩ : Independent A ((s \ x) ∪ y) ∧ Disjoint (s \ x) y := by
    apply selected_independent ho hn hX
    · intro p h
      simp only [Function.comp_apply, exchange, ite_eq_right h, Submodule.subtype_apply, hB]
    · intro p h
      change σ (e.symm p) ∈ U at h
      simp only [Function.comp_apply, exchange, ite_eq_left h, Submodule.subtype_apply, hv,
        incoming, trans_apply, inv_app, apply_symm_apply]
  have hx : x ⊆ s := take_subset _ _ _
  have hy : y ⊆ t := take_subset _ _ _
  refine ⟨_,⟨hi',?_⟩,?_,union_subset_union sdiff_subset hy⟩
  · have hc := card_le_card hx
    have h1 : 2 * x.card + 2 = U.card := old_card ho hs
    have h2 : 2 * y.card = U.card := new_card hn
    rw [card_union_of_disjoint hd,card_sdiff_of_subset hx]
    omega
  · change s \ ((s \ x) ∪ y) = x
    ext i
    have hs' : i ∈ x → i ∈ s := fun hi => hx hi
    have ht' : i ∈ s → i ∉ y := fun hi h => disjoint_left.mp hst hi (hy h)
    simp only [mem_sdiff,mem_union]; tauto

theorem tight_chart
    (hB : ∀ p, (B (Sum.inl p)).val = columns A s p)
    (hv : ∀ i, (v i).val = columns A t (e i))
    (hli : LinearIndependent F v) (hst : Disjoint s t)
    (he : s.card = (t.card - s.card) * a)
    (hshort : ∀ u, Gain A s u → u ⊆ s ∪ t → 2*a+1 ≤ distance s u) :
    Drops A s t a := by
  have hM := (chart_det_iff B v).mpr hli
  obtain ⟨σ,P,hp,hd,_,hcount,_⟩ := subdivision
    (mate_inv s D) (mateVia_inv e) (mateVia_free e) hM
  rw [singles_card] at hcount
  have hrows := rows_card (e := e)
  have hnum : P.card = t.card - s.card := by omega
  let x := fun U : Finset (Rows s D) => takePairs s Sum.inl U
  have hlow (U) (hU : U ∈ P) : a ≤ (x U).card := by
    obtain ⟨u,hu,hx,hsub⟩ := piece_drop hB hv (hp _ hU) hst
    have hb := hshort u hu hsub
    rw [hu.length,hx] at hb
    unfold x
    omega
  have hpair : (P : Set (Finset (Rows s D))).PairwiseDisjoint x :=
    fun _ hU _ hV hne => take_disjoint _ _ (hd hU hV hne)
  have hsub : P.biUnion x ⊆ s := biUnion_subset.mpr (fun _ _ => take_subset _ _ _)
  have htotal : ∑ _U ∈ P, a = s.card := by rw [sum_const,smul_eq_mul,hnum,← he]
  have hb := sum_le_sum hlow
  rw [htotal,← card_biUnion hpair] at hb
  have heq := eq_of_subset_of_card_le hsub hb
  have hfixed := (sum_eq_sum_iff_of_le hlow).mp
    (by rw [htotal,← card_biUnion hpair,heq])
  intro j hj
  obtain ⟨U,hU,hj'⟩ := mem_biUnion.mp (show j ∈ P.biUnion x from heq.symm ▸ hj)
  obtain ⟨u,hu,hx,hu'⟩ := piece_drop hB hv (hp U hU) hst
  change s \ u = x U at hx
  refine ⟨u,hu,?_,(mem_sdiff.mp (hx.symm ▸ hj' : j ∈ s \ u)).2,hu'⟩
  rw [hu.length,hx,← hfixed U hU]

end

theorem tight_span (hs : Independent A s) (ht : Independent A t)
    (hspan : Submodule.span F (Set.range (columns A s)) ≤
      Submodule.span F (Set.range (columns A t)))
    (hst : Disjoint s t) (he : s.card = (t.card - s.card) * a)
    (hshort : ∀ u, Gain A s u → u ⊆ s ∪ t → 2*a+1 ≤ distance s u) :
    Drops A s t a := by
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
  exact tight_chart hB hv (C.linearIndependent.comp e e.injective) hst he hshort

end
end UMP.Reserve
