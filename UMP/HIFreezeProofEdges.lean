import UMP.HIFreezeProofCursor
import UMP.HIDirtyPeel

/-! # Every nonzero permutation on the contact footprint respects scan order -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Finset Frozen
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_cursor (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (setup s (Blocks.active A s) N).model.ContactCursor t j x y := by
  obtain ⟨P,tree,ids,init⟩ := input_tracking hs bound
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have eq := (metered_input hs bound k).1.symm.trans hit
  rw [chartAt_eq h] at init eq
  exact (tree.hitAudit ids init (support_padded h) eq).2.2

theorem hit_visible (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (v : Vertex n r (N+1))
    (hv : v ∈ footprint t x y) : t.known v = true ∨ t.labeled v = true := by
  rcases (mem_footprint v).mp hv with path|⟨e,he,q⟩
  · have table := (outer_data hs bound hit).forest.tracked.table
    exact (List.mem_append.mp path).elim (table.paths x v) (table.paths y v)
  · have st := (hit_frozen_input hs bound hit).2.2.2.1
    obtain ⟨label,rest⟩ := st.dummy _ he
    rcases q with rfl|rfl
    · exact .inr label
    · exact rest.elim (fun z => .inl z.2.1) (fun z => .inr z.1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Frozen.Selection (Vertex n r (N+1)) ι} {σ : Equiv.Perm ι}

theorem hit_chronological (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (sel : L.vertices = footprint t x y) (term : L.term t.A σ ≠ 0) :
    let c := setup s (Blocks.active A s) N
    (c.frozen t j).positivePart.Tight (L.edges σ) ∧
      ∀ e ∈ L.edges σ, t.block e.1 ≠ t.block e.2 → c.Chronological t j x y e.1 e.2 := by
  intro c
  obtain ⟨B,m,sing,real,_,_,adm⟩ := hit_support hs bound hit
  have feas := (hit_full hs bound hit).2.2.2.1
  have tight := (adm.term_equality (s := 1) feas (sel.trans m.symm) sing term).2.mp
    (by change (B.real.card : ℤ) = 1 * (2*(j:ℤ)+1); omega)
  refine ⟨tight,?_⟩
  intro e he sep
  have both : e.1 ∈ L.vertices ∧ e.2 ∈ L.vertices := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩
  rw [sel] at both
  exact (outer_data hs bound hit).chronological (hit_cursor hs bound hit)
    (hit_frozen_input hs bound hit).2.2.2.2 (hit_visible hs bound hit _ both.1)
    (hit_visible hs bound hit _ both.2) (.inl (L.term_nonzero term he)) sep (tight.1 e he)

/-- If a family of pending endpoints is matched onto the very same family
of predecessor slots, no cyclic reassignment to later ranks is possible.
The conclusion on parent values also covers vertices outside the arms,
where different pending vertices may have the same parent. -/
theorem hit_pending_cycle (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {I : Type} [Fintype I] (v : I → Vertex n r (N+1)) (π : Equiv.Perm I)
    (pend : ∀ i, Pending t (v i)) (edges : ∀ i, Adj t.A (v i) (t.parent (v (π i)))) :
    ∀ i, t.parent (v i) = t.parent (v (π i)) ∧
      (Outer t x y (v i) → Outer t x y (v (π i)) → v i = v (π i)) := by
  let c := setup s (Blocks.active A s) N
  have a := outer_data hs bound hit
  let f := fun i => c.rank t (t.parent (v i))
  have pred (i) : t.labeled (t.parent (v i)) = true := a.core.ord.pred _ (pend i).1
  have le (i) : f i ≤ f (π i) := a.core.ord.so1 _ _ (pend i).1 (pred (π i)) (edges i)
  intro i
  have eq : f i = f (π i) := by
    by_contra ne
    have lt : ∑ l, f l < ∑ l, f (π l) :=
      sum_lt_sum (fun l _ => le l) ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
    exact lt.ne (Equiv.sum_comp π f).symm
  have same := a.core.ord.unique _ _ (pred i) (pred (π i)) eq
  exact ⟨same,fun p q => a.injective p q (pend i) (pend (π i)) same⟩

end UMP.HI.Reverse
