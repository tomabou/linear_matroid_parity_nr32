import UMP.HIFreezeProofInput

/-!
# Exact exchange certificates on both exit branches

A single insertion log for the contact table supports all exchanges,
both before and after the deletion of unused auxiliary pairs. The
contact-round distance lower bound follows directly on this table.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Finset Frozen Model.Frame Augment

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_tables (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let Z := Blocks.active A s
    let c := setup s Z N
    let D := (c.frozen t j).positivePart
    let E := embed n r (N+1)
    ∃ h : Completed A s Z, ∃ ps, Log (Set.range E) (chartAt A s N) t ps ∧
      let qs := survivors c t j ps
      let B := reduced c t j ps
      Realizes h (side ps) (chart E ps t.A) ∧ D.Feasible t.A ∧
      pairs qs = (c.view t).retained j t.dummy ∧
      Pivot.Reverse B qs ∧ Realizes h (side qs) (chart E qs B) ∧ D.Feasible B ∧
      ∃ (he : Function.Injective (names E ps)) (he' : Function.Injective (names E qs)),
        ∀ u W, W ⊆ Z → ∀ a : ↥(removed s u Z W) ≃ Fresh s u,
          Exact A s u Z W D t.A (place he (Dictionary.view a (side ps))) ∧
          Exact A s u Z W D B (place he' (Dictionary.view a (side qs))) := by
  intro Z c D E
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have init : Starts h E (chartAt A s N) := by
    rw [chartAt_eq h]
    exact starts_padded h
  obtain ⟨clock,ins,feas,st,facts⟩ := hit_frozen_input hs bound hit
  have hr := log.chain.realizes init
  have hr' := log.realizes init c j
  have he := log.chain.separate.names embed_injective
  have he' := log.chain.names_injective embed_injective (c.dropPivot t j)
  have hf := Chart.positivePart_feasible clock.nonnegative feas
  have hf' := ins.normalized clock (st.deletions setup_lines.toOriginals facts.age clock log.mem)
  refine ⟨h,ps,log,hr,hf,retained log.stored,log.built.reverse.remaining _,hr',hf',he,he',?_⟩
  intro u W hw a
  have read := st.reads setup_lines.toOriginals facts.age
  have hd : (chosen a E ps).dummy = t.dummy := (dummy_eq a).trans log.stored.symm
  have slice : (c.view t).Slice j c.roots.toFinset (originals E) t.dummy (chosen a E ps) :=
    ⟨push_covers he (covers a _),setup_layout.chosen_single a,chosen_real a,hd.le,
      by rw [hd]; exact filter_subset _ _⟩
  have ha := (Stamps.labels st read slice).admissible clock
  have ha' := (Stamps.labels st read (log.slice a setup_layout j)).admissible clock
  exact ⟨exact_of_labels a hw he hr ha hf,exact_of_labels a hw he' hr' ha' hf'⟩

theorem hit_pause (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) : Pause A s N j t := by
  obtain ⟨clock,ins,feas,_⟩ := hit_frozen_input hs bound hit
  obtain ⟨h,ps,log,_,_,kept,rev,hr,_,_,he,all⟩ := hit_tables hs bound hit
  have cert : Result h (embed n r (N+1)) (setup s (Blocks.active A s) N) t j :=
    ⟨ps,log.used,log.stored,log.built.reverse,kept,rev,hr,he,fun u W hw a => (all u W hw a).2⟩
  refine ⟨clock,ins,feas,⟨h,cert⟩,hs,?_⟩
  intro v g
  obtain ⟨u,hu,hle⟩ := nearest g
  exact (cert.shortest hu).trans hle

/-- One execution. The round index on an early exit is the returned
contact index, and the frozen matrix is the returned matrix in both cases. -/
theorem execute_frozen (hs : Independent A s) (bound : 2*n ≤ N) (k : ℕ) :
    let z := execute A s N k
    z.2 ≤ 3*(2*n)*r ∧ Ensures (Pause A s N k) (fun t j _ _ => Pause A s N j t) z.1 := by
  refine ⟨(metered_input hs bound k).2.1,?_⟩
  cases e : (execute A s N k).1 with
  | done t => exact pause_input hs bound e
  | hit t j x y => exact hit_pause hs bound e

end UMP.HI.Reverse
