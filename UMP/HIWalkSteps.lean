import UMP.HIWalkGrow
import UMP.HIWalkInsert

/-!
# Simultaneous induction for paths, names, and arm separation

The old walk gives separation and entry for this step. The old names
identify the entry at a reused blossom. None of these properties needs
to be supplied at any future state.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] {s t : State V F} {c : Config V} {k : ℕ}
    {P : State V F → Prop}

structure Forest (s : State V F) : Prop where
  tracked : Tracked s
  simple : SimplePaths s
  walks : Walks s

theorem Forest.start (c : Config V) (A : V → V → F) : Forest (c.start A) :=
  ⟨.start _ _,(simple_start _ _).nd,.start _ _⟩

variable [Field F]

theorem Forest.entries : c.Entries (fun s : State V F => P s ∧ Forest s) :=
  fun {_ _ _ _} a h _ _ => a.2.walks.entry a.2.simple a.2.tracked.dormant a.2.tracked.names h

theorem Forest.low : c.LowApart (fun s : State V F => P s ∧ Forest s) :=
  fun {_ _ _ _} a p lx ly h _ => a.2.walks.apart p lx ly h

variable [Fintype V] [DecidableEq F]

theorem BeforeStep.walks (inv : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (old : Forest s) : Walks t := by
  have ok := step.ready.good
  have core := inv.table s ⟨ok,old.tracked.table⟩
  have sp := inv.space s ok
  cases step with
  | grow _ _ _ slot inp un hit =>
    exact old.walks.discover core sp (core.virgin inp un).1 (core.ord.slots _ _ _ slot).1 _
  | @blossom h i j x y scan kh hh hi hj high lower hit sep same =>
    obtain ⟨f,found,r,branch⟩ := (inv.shape scan kh hh hi hj high lower hit sep same).found
    have lx := (core.ord.slots _ _ _ high).1
    have ly := (core.ord.slots _ _ _ lower).1
    change Walks (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact m.walks old.walks old.simple core sp r found high ly hit
    · have e := old.tracked.exits
      have name := (old.tracked.names.two _ _ (e.last found) (e.right found)
        eq (s.fork_spec found).1).1
      rw [reuse_eq eq found]
      exact old.walks.reuse old.simple found lx ly r eq name

theorem BeforeStep.forest (inv : c.BeforeStep P) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (old : Forest s) : Forest t := by
  refine ⟨inv.trackAt old.simple ?_ step old.tracked,
    inv.preserveSimpleAt ?_ ne step old.tracked.table old.simple,inv.walks step old⟩
  · intro x y f found _ _
    exact old.walks.entry old.simple old.tracked.dormant old.tracked.names found
  · intro x y f lx ly found _
    exact old.walks.apart old.simple lx ly found

theorem Invariant.withForest (inv : c.Invariant P) (ne : ∀ y ∈ c.input, c.mate y ≠ y) :
    c.Invariant (fun s => P s ∧ Forest s) where
  core s h := inv.core s h.1
  space s h := inv.space s h.1
  shape := fun {_ _ _ _ _ _ _} g => inv.shape ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩
  safe := by
    intro s k t m
    have step : c.model.Mutation P s k t := by
      cases m with
      | grow g i j u v b e => exact .grow ⟨g.good.1,g.fits,g.edge,g.free⟩ i j u v b e
      | blossom g kh hh i j u v b e h =>
        exact .blossom ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩ kh hh i j u v b e h
    exact ⟨inv.safe step,inv.beforeStep.forest ne step m.ready.good.2⟩

end UMP.HI.Config
