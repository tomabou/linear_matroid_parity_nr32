import UMP.Problem

/-!
# Comparing two independent selections without exchanging an optimal pair

A projection onto the larger span can be chosen injective on the smaller
one, over the original field, including F₂. Every independent selection
in the projected instance lifts to the input. This lets the subdivision
argument compare an arbitrary better selection to the current one.
-/

namespace UMP

open Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private theorem outside (p : Submodule F V) (h : p ≠ ⊤) : ∃ x, x ∉ p := by
  by_contra! hh
  exact h (top_unique fun x _ => hh x)

/-- Two proper vector subspaces cannot cover the whole space. -/
theorem outside_both {p q : Submodule F V} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    ∃ x, x ∉ p ∧ x ∉ q := by
  obtain ⟨x, hx⟩ := outside p hp
  obtain ⟨y, hy⟩ := outside q hq
  by_cases hxq : x ∈ q
  · by_cases hyp : y ∈ p
    · refine ⟨x+y, fun h => hx ?_, fun h => hy ?_⟩
      · simpa using p.sub_mem h hyp
      · simpa using q.sub_mem h hxq
    · exact ⟨y, hyp, hy⟩
  · exact ⟨x, hx, hxq⟩

private theorem enlarge {p w : Submodule F V} {x : V}
    (hd : Disjoint p w) (hx : x ∉ p ⊔ w) :
    Disjoint p (w ⊔ span F {x}) := by
  have hx' := Submodule.disjoint_span_singleton_of_notMem hx
  rw [Submodule.disjoint_def]
  intro z hz h
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h
  have h0 : b = 0 := by
    apply Submodule.disjoint_def.mp hx' b _ hb
    have he' : b = z - a := by rw [← he]; abel
    rw [he']
    exact Submodule.sub_mem _ (mem_sup_left hz) (mem_sup_right ha)
  rw [h0, add_zero] at he
  exact Submodule.disjoint_def.mp hd _ hz (he ▸ ha)

variable [FiniteDimensional F V]

theorem common_kernel (p q : Submodule F V) (h : finrank F p ≤ finrank F q) :
    ∃ w, Disjoint p w ∧ IsCompl q w := by
  obtain ⟨w, ⟨hp, hq⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun w : Submodule F V => Disjoint p w ∧ Disjoint q w) ⟨⊥, by simp⟩
  refine ⟨w, hp, hq, codisjoint_iff.mpr ?_⟩
  by_contra hqtop
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hqtop)
  have hpw := Submodule.finrank_sup_add_finrank_inf_eq p w
  have hqw := Submodule.finrank_sup_add_finrank_inf_eq q w
  rw [disjoint_iff.mp hp] at hpw
  rw [disjoint_iff.mp hq] at hqw
  have hptop : p ⊔ w ≠ ⊤ := by
    intro he
    rw [he] at hpw
    omega
  obtain ⟨x,hx,hy⟩ := outside_both hptop hqtop
  have hm : w ⊔ span F {x} ≤ w :=
    hmax ⟨enlarge hp hx, enlarge hq hy⟩ le_sup_left
  exact hx (mem_sup_right (hm (mem_sup_right (mem_span_singleton_self x))))

variable {r n : ℕ} {A : PairMatrix F r n} {s t : Selection n}

theorem project_comparison (hs : Independent A s) (ht : Independent A t)
    (h : s.card ≤ t.card) :
    ∃ B : PairMatrix F r n, Independent B s ∧ Independent B t ∧
      span F (Set.range (columns B s)) ≤ span F (Set.range (columns B t)) ∧
      ∀ u, Independent B u → Independent A u := by
  let p := span F (Set.range (columns A s))
  let q := span F (Set.range (columns A t))
  have hd : finrank F p ≤ finrank F q := by
    unfold p q
    rw [finrank_span_eq_card hs, finrank_span_eq_card ht]
    simp only [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_right _ h
  obtain ⟨w, hp, hq⟩ := common_kernel p q hd
  let π := q.projection w hq
  let B : PairMatrix F r n := Matrix.of fun i j => π (fun k => A k j) i
  have ht' : columns B t = columns A t := by
    funext j
    exact Submodule.projection_apply_of_mem_left hq
      (show columns A t j ∈ q from subset_span (Set.mem_range_self j))
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · refine LinearIndependent.map_injOn hs π ?_
    intro x hx y hy hxy
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hp _ (p.sub_mem hx hy)
    exact (Submodule.projection_apply_eq_zero_iff hq).mp
      (show π (x-y) = 0 by rw [map_sub, hxy, sub_self])
  · unfold Independent
    rwa [ht']
  · rw [ht', Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.projection_apply_mem hq (columns A s j)
  · intro u hu
    exact LinearIndependent.of_comp π (v := columns A u) hu

end UMP
