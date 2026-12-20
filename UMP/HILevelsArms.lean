import UMP.HILevels
import UMP.HIEntryFork
import UMP.HIEntryGrow

/-! # The level rule on all arrivals of an actual Blossom -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s t w : State V F} {c : Config V} {k h i j : ℕ} {x y z : V} {f : Fork V}
  {P : State V F → Prop}

theorem Route.level (r : c.Route s x y f) (core : c.Core s) (hh : h ≤ 2*k+1)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (hz : arrivals s f z)
    (pre : split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z))) :
    c.LevelOK z (w.armsPath f x y z) := by
  obtain ⟨a,b,eq,fr,m⟩ := pre
  have hl : s.labeled (s.parent z) = true := core.ord.pred z (r.known _ (f.contains _ hz.1))
  have color := r.color _ hl
  have ne := core.bi.flip (r.tree _ hz)
  by_cases top : z ∈ f.high
  · simp only [chosen,top,ite_true] at eq
    rw [eq] at high
    simp only [State.armsPath,top,ite_true,eq]
    obtain ⟨mass,sum⟩ := (Path.Turn.of_split fr m high low).upper
    exact ⟨mass,other_side color ne (by omega)⟩
  · simp only [chosen,ite_eq_right top] at eq
    rw [eq] at low
    simp only [State.armsPath,ite_eq_right top,eq]
    obtain ⟨mass,sum⟩ := (Path.Turn.of_split fr m low high).upper
    exact ⟨mass,other_side color ne (by omega)⟩

omit [Field F] [Fintype V] [DecidableEq F] in
theorem Levels.install (a : c.Levels w)
    (fresh : ∀ z ∈ w.batch c f, c.LevelOK z (w.armsPath f x y z))
    (ret : Option (V × V)) :
    c.Levels (w.install c (w.batch c f) (w.armsPath f x y) ret) := by
  intro z hz
  simp only [State.install,Bool.or_eq_true,List.contains_iff_mem] at hz ⊢
  split
  · next h => exact fresh z h
  · next h => exact a _ (hz.resolve_right h)

theorem Levels.merge (a : c.Levels s) (core : c.Core s) (sp : c.Space s)
    (shape : c.Geometry s x y) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y) :
    c.Levels (c.merge s k x y) := by
  obtain ⟨f,found,r,branch⟩ := shape.found
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    let d := c.step s f g
    have v := m.valid core sp
    have pv := a.pivot m.splice (v.sideT.trans v.side.symm)
    have hx : Path.At c.real ((s.pivot d).path x) h := ex ▸ core.pivot_mass m.splice lx
    have hy : Path.At c.real ((s.pivot d).path y) (2*k+1-h) := ey ▸ core.pivot_mass m.splice ly
    refine pv.install (f := f) (x := x) (y := y) ?_ (some (g,d.bud))
    intro z hz
    obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
    have arr : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
    have old : d.old z := sp.old (.inr (r.known _ (f.contains s arm)))
    exact r.level core hh hx hy arr
      (r.after m.splice eq rfl arr old (by unfold chosen; split <;> assumption))
  · rw [reuse_eq eq found]
    have hx : Path.At c.real (s.path x) h := ex ▸ core.mass _ lx
    have hy : Path.At c.real (s.path y) (2*k+1-h) := ey ▸ core.mass _ ly
    refine a.install (f := f) (x := x) (y := y) ?_ none
    intro z hz
    have arr : arrivals s f z := State.batch_mem.mp hz
    exact r.level core hh hx hy arr (r.before arr)

theorem BeforeStep.levels (a : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (old : c.Levels s) : c.Levels t := by
  have loc := a.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := a.space s step.ready.good
  cases step with
  | grow _ _ _ slot inp un edge =>
    obtain ⟨line,_,same,ry,rm⟩ := loc.virgin inp un
    exact old.discover loc sp line (loc.ord.slots _ _ _ slot).1 ry rm same edge
  | blossom scan kh hh hi hj high low edge sep same =>
    exact old.merge loc.toCore sp (a.shape scan kh hh hi hj high low edge sep same) hh high low

theorem BeforeStep.entry (a : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (old : Entry s) : Entry t := by
  have loc := a.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := a.space s step.ready.good
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact old.discover loc sp (loc.virgin inp un).1 (loc.ord.slots _ _ _ slot).1 edge
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high low edge sep same).found
    have lx := (loc.ord.slots _ _ _ high).1
    have ly := (loc.ord.slots _ _ _ low).1
    change Entry (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact m.entries old p loc sp r found lx ly
    · rw [reuse_eq eq found]
      exact old.reuse loc.toCore found p.simple lx ly

end UMP.HI.Config
