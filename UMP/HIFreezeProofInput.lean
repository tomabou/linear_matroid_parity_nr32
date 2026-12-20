import UMP.HIFreezeProofChart
import UMP.HIHitMinor

/-!
# Freeze the actual search table on a hit

No auxiliary pivots are reversed here. In particular the support on the
contact paths includes every inserted dummy, even those not split by a
positive cut. Only the filter on the *cut family* is used in Admissible.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Model.Frame Augment
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem input_tracking (hs : Independent A s) (bound : 2*n ≤ N) :
    let c := setup s (Blocks.active A s) N
    ∃ P, c.SearchTree P ∧ c.Names P (originals (embed n r (N+1))) ∧
      P (c.start (chartAt A s N)) := by
  intro c
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have bank := setup_bank (s := s) (Z := Blocks.active A s) bound
  have rules := (input_rankRules hs bound).search bank ne setup_lines.inv
  have inv := rules.invariant bank ne
  have init : c.Context (c.History (chartAt A s N)) (c.start (chartAt A s N)) :=
    ⟨(seed (N := N) (Blocks.table A s)).history,setup_supply _ _ _,.start _ _,.start _ _⟩
  have arms := (inv.geometryLaw.recover bank ne).withForest ne
  have tree := (arms.withSimple Forest.low ne).fromEntries (fun _ h => h.2.2)
    (fun {_ _ _ _} h => Forest.entries
      (P := fun z => c.Context (c.History (chartAt A s N)) z ∧ c.Supply z) h.1)
  have tr := tree.with_exits (fun _ h => h.1.1.2.2)
  have forked := tr.forked (fun _ h => h.2)
  refine ⟨_,(tr.with_defaults (fun _ h => h.2)).tracked setup_lines forked,
    setup_lines.names forked,⟨⟨?_,Exits.start _ _⟩,fun _ _ => rfl⟩,Roster.start _ _ _⟩
  exact ⟨⟨⟨⟨⟨init,setup_supply _ _ _⟩,.start _ _⟩,.start _ _,(simple_start _ _).nd⟩,
    .start _ _⟩,quiet_start _ _⟩

theorem hit_frozen_input (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := c.frozen t j
    D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A ∧
      c.Marked (originals (embed n r (N+1))) t ∧ c.Facts j t := by
  obtain ⟨P,tree,ids,init⟩ := input_tracking hs bound
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have eq := (metered_input hs bound k).1.symm.trans hit
  rw [chartAt_eq h] at init eq
  exact tree.hitFrozen ids init (support_padded h) eq

theorem hit_full (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := c.frozen t j
    D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A ∧
      D.positivePart.Feasible t.A ∧
      ∀ B, (c.view t).Slice j c.roots.toFinset (originals (embed n r (N+1))) t.dummy B →
        D.Labels (c.view t).time B ∧ D.positivePart.Admissible B := by
  obtain ⟨clock,ins,feas,st,facts⟩ := hit_frozen_input hs bound hit
  refine ⟨clock,ins,feas,Chart.positivePart_feasible clock.nonnegative feas,?_⟩
  intro B slice
  have labels := Stamps.labels st (st.reads setup_lines.toOriginals facts.age) slice
  exact ⟨labels,labels.admissible clock⟩

theorem hit_support (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := c.frozen t j
    ∃ B : Support (Vertex n r (N+1)), B.vertices = footprint t x y ∧ B.singles.card = 2 ∧
      B.real.card = 2*j+1 ∧ B.dummy = t.dummy ∧ D.Labels (c.view t).time B ∧
      D.positivePart.Admissible B := by
  intro c D
  let u := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
  let R := Blocks.active A s \ spent (t.path x ++ t.path y)
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  obtain ⟨ss,sz⟩ := hit_spent hs bound hit
  have dim : 2*u.card + R.card = r := by
    have size : u.card = s.card + 1 := (hit_shape hs bound hit).1
    have card : R.card = (Blocks.active A s).card - 2 := by
      unfold R
      rw [card_sdiff_of_subset ss,sz]
    have := card_le_card ss
    have := h.2
    omega
  have sub : R ⊆ Blocks.active A s := sdiff_subset
  let e := Fintype.equivOfCardEq ((dimensions (t := u) h sub).mpr dim)
  have he := log.chain.separate.names embed_injective
  have hd : (chosen e (embed n r (N+1)) ps).dummy = t.dummy :=
    (dummy_eq e).trans log.stored.symm
  obtain ⟨sing,real⟩ := chosen_counts e he
  rw [show Blocks.active A s \ R = _ from Finset.sdiff_sdiff_eq_self ss,sz] at sing
  refine ⟨_,(chosen_vertices e he).symm.trans (hit_footprint hs bound hit log e),
    sing,real.trans (hit_shape hs bound hit).2,hd,?_⟩
  exact (hit_full hs bound hit).2.2.2.2 _ ⟨push_covers he (covers e _),
    setup_layout.chosen_single e,chosen_real e,hd.le,by rw [hd]; exact filter_subset _ _⟩

end UMP.HI.Reverse
