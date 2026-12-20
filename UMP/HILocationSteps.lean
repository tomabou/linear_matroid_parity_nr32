import UMP.HILocations

/-! # Slot and parent invariants through each of the four concrete updates -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}

omit [Field F] [DecidableEq F] in
theorem Locations.join (a : c.Locations s) {mask : V → Bool} {b v : V} :
    c.Locations (s.join k mask b v) := ⟨a.pos,a.slots,a.parent⟩

theorem BeforeStep.locations (pre : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (a : c.Locations s) : c.Locations t := by
  have ok := step.ready.good
  have loc := pre.table s ⟨ok,p.tracked.table⟩
  have sp := pre.space _ ok
  have tab := p.tracked.table
  cases step with
  | @grow i j u y scan hi hj slot inp un edge =>
    have line := (loc.virgin inp un).1
    have lab : s.labeled u = true := (loc.ord.slots _ _ _ slot).1
    have prep : c.Locations (c.prepare s u y) := a.prepare lab
    have off := (line.fresh _ (.inl rfl)).2
    have mate : s.labeled (c.mate y) = false := (line.fresh _ (.inr rfl)).2
    change c.Locations (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) with
    | false => exact prep.lower tab.budget ⟨off,mate⟩ (s.path u) none
    | true =>
      let d := c.make s u y (c.pair y)
      let w := c.prepare s u y
      have data := immediate_data (k := k) (d := d) loc sp line rfl lab
        (edge_iff.mp edge) (edge_iff.mp flag)
      have b := data.extension.toSplice
      have m : c.Splice w d := ⟨b.budget,b.anchor,b.fresh,b.bud,b.tip,b.meet⟩
      have budget := ((tab.prepare (c := c) (u := u) (y := y)).pivot (d := d) m.anchor).budget
      have oy : y ≠ d.tip := (data.valid.old_of_adj (edge_iff.mp edge).symm).2
      have om : c.mate y ≠ d.tip := (data.valid.old_of_adj (edge_iff.mp flag).symm).2
      exact ((prep.pivot m).lower (y := y) budget (by simp [State.pivot,prepare,off,mate,oy,om])
        (s.path u ++ [d.bud,d.tip]) (some d.tip)).join
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,_,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change c.Locations (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      exact ((a.pivot m.splice).install (tab.pivot (d := d) m.splice.anchor).budget
        f ((s.pivot d).armsPath f x y) (some (g,d.bud))).join
    · rw [reuse_eq eq found]
      exact (a.install tab.budget f (s.armsPath f x y) none).join

end UMP.HI.Config
