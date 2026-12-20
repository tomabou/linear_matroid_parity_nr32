import UMP.HISlotSteps

/-! # Chronology of guarded mutations without a post-state invariant -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

open Model

def StageBounds (c : Config V) (s : State V F) (k : ℕ) :=
  c.model.Bound s k ∧ c.model.OpenBound s k

theorem StageBounds.le (a : c.StageBounds s h) (step : c.model.Mutation P s k t) : h ≤ k := by
  cases step with
  | @grow i j u v _ _ _ slot inp un edge =>
    exact a.2 k i j ⟨u,v,slot,inp,un,edge⟩
  | @blossom p i j u v _ kp hp _ _ high low edge sep _ =>
    have := a.1 p i (2*k+1-p) j ⟨by omega,u,v,high,low,edge,sep⟩
    omega

theorem BeforeStep.stage (pre : c.BeforeStep P) (step : c.model.Mutation P s k t) :
    c.StageBounds t k := by
  have core := pre.core _ step.ready.good
  have sp := pre.space _ step.ready.good
  cases step with
  | @grow i j u v scan _ _ slot inp un edge =>
    have line := (core.virgin inp un).1
    obtain ⟨paths,lo⟩ := core.lower_data sp (c.model.edge s u (c.mate v)) slot inp un
    have r := core.grow_read (k := k) (u := u) sp line (c.model.edge s u (c.mate v))
    have a := lo.append r un
    have slots := a.slots r.old r.unseen r.apart
    have bins := Bins.of_table lo.after (lo.good r slot un edge) le_rfl r.input
    obtain ⟨fit,src⟩ := (core.grow_op sp line slot edge).spec slots bins
    have disc := slots.discovery src scan inp lo.seen (by
      rintro z (rfl|rfl)
      · exact ⟨un,j,inp⟩
      · exact ⟨lo.unseen,lo.found⟩) (by
        intro p b z pos nz
        obtain ⟨_,hz,eq⟩ := a.at_end pos nz
        rw [List.mem_singleton.mp hz] at eq
        exact eq.symm.trans lo.level)
    have adv := disc.advance (P := fun _ => True)
      ⟨trivial,scan.fits,scan.edge,scan.free⟩ trivial fit
    refine ⟨adv.edge,?_⟩
    intro p a b e
    have := adv.free _ _ _ e
    omega
  | blossom scan kh hh hi hj high low edge sep same =>
    have shape := pre.shape scan kh hh hi hj high low edge sep same
    obtain ⟨w,f,m⟩ := shape.raised core sp high low edge
    have r := m.read
    have slots := (m.arms.append r).slots r.old r.unseen r.apart
    have bins := Bins.of_table m.arms.after (m.arms.good r hh) le_rfl r.input
    obtain ⟨fit,src⟩ := m.op.spec slots bins
    have merger := slots.merger m.arms.ord (m.arms.suffix r hh high low edge) src kh
    have adv := merger.advance (P := fun _ => True)
      ⟨⟨trivial,scan.fits,scan.edge,scan.free⟩,scan.cursor⟩ hh trivial fit
    exact ⟨adv.edge,fun _ _ _ e => (Nat.le_succ k).trans (adv.free _ _ _ e)⟩

theorem BeforeStep.frame (pre : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (ret : s.Quiet) (facts : c.Facts k s) : c.Facts k t ∧ t.Quiet := by
  have loc := pre.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := pre.space _ step.ready.good
  cases step with
  | grow _ _ _ slot inp un e =>
    exact ⟨(loc.grow sp facts slot inp un e).1,quiet_discover ret _⟩
  | @blossom h i j x y scan kh hh hi hj high low e sep same =>
    refine ⟨?_,quiet_merge ret⟩
    obtain ⟨f,eq,r,choice⟩ := (pre.shape scan kh hh hi hj high low e sep same).found
    change c.Facts k (c.merge s k x y)
    by_cases diff : f.left ≠ f.right
    · have tr := p.tracked
      have entry := p.walks.entry p.simple tr.dormant tr.names eq
      have bud := tr.names.inherit_of_entry tr.exits tr.dormant p.simple eq diff r.known entry
      rw [reuse_eq diff eq]
      exact (loc.reuse facts ret r bud (s.fork_spec eq).1 hh high low (bne_iff_ne.mp sep)).1
    · obtain ⟨g,m⟩ := choice (not_not.mp diff)
      rw [m.merge eq]
      exact (m.advance loc sp r facts ret hh high low).1

end UMP.HI.Config
