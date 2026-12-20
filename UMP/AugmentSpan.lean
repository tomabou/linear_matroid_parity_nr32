import UMP.AugmentBasesDef

/-!
# The target of any shortest gain spans the old selection

An old endpoint outside the target span would allow us to insert its entire
pair in a new target of the same size. We protect all common pairs and the
inserted pair, then extend to a basis of the union. At most one endpoint
is left out. Discarding the pair that contains it gives a closer gain.
-/

namespace UMP.Augment

open Finset Module Submodule
noncomputable section
open scoped Classical

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]

theorem extend_finset [Fintype ι] {f : ι → V} {L W : Finset ι}
    (hL : LinearIndepOn F f L) (hle : L ⊆ W) :
    ∃ E : Finset ι, L ⊆ E ∧ E ⊆ W ∧ LinearIndepOn F f E ∧
      span F (f '' E) = span F (f '' W) := by
  have hL' : (L : Set ι) ⊆ W := hle
  let e := hL.extend hL'
  refine ⟨e.toFinset, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact Set.mem_toFinset.mpr (hL.subset_extend hL' hi)
  · intro i hi
    exact hL.extend_subset hL' (Set.mem_toFinset.mp hi)
  · rw [Set.coe_toFinset]
    exact hL.linearIndepOn_extend hL'
  · rw [Set.coe_toFinset]
    exact hL.span_image_extend_eq_span_image hL'

theorem span_card {f : ι → V} {E : Finset ι} (h : LinearIndepOn F f E) :
    finrank F (span F (f '' E)) = E.card := by
  rw [← Set.range_domRestrict, finrank_span_eq_card h.linearIndependent_restrict]
  exact Fintype.card_coe E

variable {r n : ℕ} {s t : Selection n} {A : PairMatrix F r n}

def pairSet (s : Selection n) := s ×ˢ (univ : Finset Bool)

def col (A : PairMatrix F r n) (p : Fin n × Bool) : Fin r → F :=
  fun i => A i p

@[simp] theorem mem_pairSet {p : Fin n × Bool} : p ∈ pairSet s ↔ p.1 ∈ s := by
  simp [pairSet]

@[simp] theorem pairSet_card (s : Selection n) : (pairSet s).card = 2 * s.card := by
  simp [pairSet, Nat.mul_comm]

theorem pairSet_mono (h : s ⊆ t) : pairSet s ⊆ pairSet t :=
  fun _ hx => mem_pairSet.mpr (h (mem_pairSet.mp hx))

theorem indep_pairSet : Independent A s ↔ LinearIndepOn F (col A) (pairSet s) := by
  let e : (↥s × Bool) ≃ ↥(pairSet s) :=
    ⟨fun i => ⟨(i.1.val,i.2),mem_pairSet.mpr i.1.property⟩,
      fun j => (⟨j.val.1,mem_pairSet.mp j.property⟩,j.val.2), fun _ => rfl, fun _ => rfl⟩
  rw [← linearIndependent_restrict_iff]
  exact linearIndependent_equiv (R := F) (f := fun i : ↥(pairSet s) => col A i.val) e

omit [Field F] in
theorem image_pairSet (A : PairMatrix F r n) (s : Selection n) :
    col A '' (pairSet s : Set (Fin n × Bool)) = Set.range (columns A s) := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(⟨i.1, mem_pairSet.mp hi⟩,i.2),rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(i.1.val,i.2),mem_pairSet.mpr i.1.property,rfl⟩

/-- A pair containing an endpoint outside the larger span can replace
one pair of the larger solution without losing any common pair. -/
theorem restore_missing_pair (hs : Independent A s) (ht : Independent A t)
    (hlt : s.card < t.card) {x : Fin n} {b : Bool} (hx : x ∈ s)
    (hout : col A (x,b) ∉ span F (Set.range (columns A t))) :
    ∃ w ∈ t, w ∉ s ∧ x ∉ t ∧ Independent A (insert x (t.erase w)) := by
  rw [← image_pairSet] at hout
  have hxt : x ∉ t := fun h => hout (subset_span ⟨(x,b), mem_pairSet.mpr h, rfl⟩)
  let L := pairSet (insert x (s ∩ t))
  let W := pairSet (insert x t)
  let B := insert (x,b) (pairSet t)
  have hL : LinearIndepOn F (col A) L :=
    indep_pairSet.mp (hs.subset (insert_subset hx inter_subset_left))
  have hLW : L ⊆ W :=
    pairSet_mono (insert_subset (mem_insert_self _ _) (inter_subset_right.trans (subset_insert _ _)))
  obtain ⟨E,hLE,hEW,hE,hspan⟩ := extend_finset hL hLW
  have hB : LinearIndepOn F (col A) B := by
    unfold B
    rw [coe_insert]
    exact (indep_pairSet.mp ht).insert hout
  have hBW : B ⊆ W := insert_subset (mem_pairSet.mpr (mem_insert_self _ _))
    (pairSet_mono (subset_insert _ _))
  have hcard : B.card ≤ E.card := by
    rw [← span_card hB, ← span_card hE, hspan]
    exact Submodule.finrank_mono (span_mono (Set.image_mono hBW))
  have hbc : B.card = 2 * t.card + 1 := by
    rw [show B = insert (x,b) (pairSet t) from rfl,
      card_insert_of_notMem (show (x,b) ∉ pairSet t from fun h => hxt (mem_pairSet.mp h)),
      pairSet_card]
  have hwc : W.card = 2 * (t.card + 1) := by
    unfold W
    rw [pairSet_card, card_insert_of_notMem hxt]
  have hmiss : (W \ E).card ≤ 1 := by
    rw [card_sdiff_of_subset hEW]
    omega
  obtain ⟨w,hw,hws,hm⟩ : ∃ w ∈ t, w ∉ s ∧ ∀ p ∈ W \ E, p.1 = w := by
    by_cases h : (W \ E).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨hw,he⟩ := mem_sdiff.mp hp
      have hp' : p.1 ∉ insert x (s ∩ t) := fun h => he (hLE (mem_pairSet.mpr h))
      have hx' : p.1 ≠ x := fun he => hp' (mem_insert.mpr (Or.inl he))
      have ht' := (mem_insert.mp (mem_pairSet.mp hw)).resolve_left hx'
      have hs' : p.1 ∉ s :=
        fun h => hp' (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨h,ht'⟩)))
      exact ⟨p.1,ht',hs',fun q hq => congrArg Prod.fst (card_le_one_iff.mp hmiss hq hp)⟩
    · obtain ⟨w,hw,hws⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨w,hw,hws,fun p hp => (h ⟨p,hp⟩).elim⟩
  refine ⟨w,hw,hws,hxt,indep_pairSet.mpr (hE.mono ?_)⟩
  intro p hp
  rcases mem_insert.mp (mem_pairSet.mp hp) with hx' | he
  · exact hLE (mem_pairSet.mpr (mem_insert.mpr (Or.inl hx')))
  · obtain ⟨hneq,hpt⟩ := mem_erase.mp he
    by_contra h
    exact hneq (hm p (mem_sdiff.mpr ⟨mem_pairSet.mpr (mem_insert.mpr (Or.inr hpt)),h⟩))

/-- Nearest larger independent selections retain the full old span. -/
theorem nearest_span (hs : Independent A s) (ht : Independent A t)
    (hlt : s.card < t.card)
    (hmin : ∀ u, Independent A u → u.card = t.card → distance s t ≤ distance s u) :
    span F (Set.range (columns A s)) ≤ span F (Set.range (columns A t)) := by
  apply span_le.mpr
  rintro _ ⟨⟨x,b⟩,rfl⟩
  by_contra hout
  obtain ⟨w,hw,hws,hxt,hu⟩ := restore_missing_pair hs ht hlt (b := b) x.property hout
  let u := insert x.val (t.erase w)
  have hcu : u.card = t.card := by
    unfold u
    rw [card_insert_of_notMem (fun h => hxt (mem_erase.mp h).2), card_erase_of_mem hw]
    omega
  have hcloser : s \ u ⊂ s \ t := by
    apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨x.val,mem_sdiff.mpr ⟨x.property,hxt⟩,
        fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)⟩
    intro i hi
    obtain ⟨his,hiu⟩ := mem_sdiff.mp hi
    have hiw : i ≠ w := fun e => hws (e ▸ his)
    exact mem_sdiff.mpr ⟨his, fun hit => hiu (mem_insert.mpr (Or.inr
      (mem_erase.mpr ⟨hiw,hit⟩)))⟩
  have hlt' := card_lt_card hcloser
  have hst := hmin u hu hcu
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  have h₃ := card_sdiff_add_card_inter s u
  have h₄ := card_sdiff_add_card_inter u s
  rw [inter_comm t s] at h₂
  rw [inter_comm u s] at h₄
  unfold distance at hst
  omega

theorem shortest_span (hs : Independent A s) (ht : Shortest A s t) :
    span F (Set.range (columns A s)) ≤ span F (Set.range (columns A t)) :=
  nearest_span hs ht.1.1 (by have := ht.1.2; omega)
    fun u hu he => ht.2 u ⟨hu,he.trans ht.1.2⟩

end
end UMP.Augment
