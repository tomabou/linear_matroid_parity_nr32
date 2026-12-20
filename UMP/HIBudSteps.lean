import UMP.HIBudFork

/-!
# Propagate bud identities through guarded Grow and Blossom steps

The only reuse-specific input concerns entry on strict arms. The
constructor for the full search tree derives Inherit at every fork.
-/

namespace UMP.HI.Config
open Model
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}

structure Tracked (s : State V F) : Prop where
  table : Maintained s
  names : BudNames s
  exits : Exits s
  dormant : Dormant s

omit [Field F] [DecidableEq F] [Fintype V] in
theorem Tracked.start (c : Config V) (A : V → V → F) : Tracked (c.start A) :=
  ⟨.start _ _,.start _ _,.start _ _,.start _ _⟩

def Entries (c : Config V) (P : State V F → Prop) :=
  ∀ ⦃s x y f⦄, P s → s.fork x y = some f → c.Route s x y f → f.left ≠ f.right → ArmEntry s f

theorem BeforeStep.trackAt (a : c.BeforeStep P) (simple : SimplePaths s)
    (entries : ∀ ⦃x y f⦄, s.fork x y = some f → c.Route s x y f → f.left ≠ f.right →
      ArmEntry s f) (step : c.model.Mutation P s k t) (old : Tracked s) :
    Tracked t := by
  have ok := step.ready.good
  have core := a.table s ⟨ok,old.table⟩
  have sp := a.space _ ok
  refine ⟨a.maintain step old.table,?_,a.exits simple step old.exits,?_⟩
  · cases step with
    | @grow i j u v scan _ _ slot inp un hit =>
      obtain ⟨p,_,side,_⟩ := core.virgin inp un
      have lab := (core.ord.slots _ _ _ slot).1
      change BudNames (c.discover s k u v (c.model.edge s u (c.mate v)))
      cases flag : c.model.edge s u (c.mate v) with
      | false => exact old.names.plain (core.line p side)
      | true =>
        let d := c.make s u v (c.pair v)
        have reg := immediate_register (k := k) (d := d) core sp p rfl lab
          (edge_iff.mp hit) (edge_iff.mp flag)
        exact old.names.register core.toCore reg (fun _ => rfl)
    | @blossom h i j u v scan kh hh hi hj high low hit sep same =>
      obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high low hit sep same).found
      change BudNames (c.merge s k u v)
      by_cases eq : f.left = f.right
      · obtain ⟨g,m⟩ := branch eq
        rw [m.merge found]
        exact old.names.register core.toCore (m.register core sp r) (fun _ => rfl)
      · have bud := old.names.inherit_of_entry old.exits old.dormant simple
          found eq r.known (entries found r eq)
        rw [reuse_eq eq found]
        exact old.names.register core.toCore (bud.register _ _ _ _) (fun _ => rfl)
  · cases step with
    | grow => exact old.dormant.discover _
    | blossom => exact old.dormant.merge

theorem Invariant.track (a : c.Invariant P) (simple : ∀ z, P z → SimplePaths z)
    (entries : c.Entries P) (step : c.model.Mutation P s k t) (old : Tracked s) :
    Tracked t :=
  a.beforeStep.trackAt (simple s step.ready.good) (fun {_ _ _} => entries step.ready.good) step old

theorem Invariant.tracked (a : c.Invariant P) (simple : ∀ z, P z → SimplePaths z)
    (entries : c.Entries P) : c.Invariant (fun s => P s ∧ Tracked s) where
  core s h := a.core s h.1
  space s h := a.space s h.1
  shape := fun {_ _ _ _ _ _ _} g => a.shape ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩
  safe := by
    intro s k t m
    have step : c.model.Mutation P s k t := by
      cases m with
      | grow g i j u v b e => exact .grow ⟨g.good.1,g.fits,g.edge,g.free⟩ i j u v b e
      | blossom g kh hh i j u v b e h =>
        exact .blossom ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩ kh hh i j u v b e h
    exact ⟨a.safe step,a.track simple entries step m.ready.good.2⟩

theorem Invariant.fromEntries (a : c.Invariant P) (simple : ∀ z, P z → SimplePaths z)
    (entries : c.Entries P) : c.SearchTree (fun s => (P s ∧ Tracked s) ∧ s.Quiet) := by
  apply (a.tracked simple entries).searchTree
  · exact fun s h => a.table s ⟨h.1,h.2.table⟩
  · intro s x y f h found route diff
    exact h.2.names.inherit_of_entry h.2.exits h.2.dormant (simple s h.1) found diff
      route.known (entries h.1 found route diff)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r a : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

theorem fastStep_from_entries (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (inv : (setup s (Blocks.active A s) (2*n+r)).Invariant P)
    (simple : ∀ t, P t → SimplePaths t)
    (entries : (setup s (Blocks.active A s) (2*n+r)).Entries P)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_spec ha hs (inv.fromEntries simple entries) (fun t h => simple t h.1.1)
    ⟨⟨ok,.start _ _⟩,quiet_start _ _⟩

end UMP.HI.Reverse
