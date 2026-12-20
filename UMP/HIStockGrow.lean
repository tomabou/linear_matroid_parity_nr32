import UMP.HIStockExit

/-! # The path exit property during the concrete search -/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] {c : Config V} {A : V → V → F}
  {s t : State V F} {x y u : V} {k i : ℕ} {P : State V F → Prop}

theorem Exits.start (c : Config V) (A : V → V → F) : Exits (c.start A) := by
  apply Exits.of_leaves
  intro z
  apply Leaves.closed
  intro w h
  by_cases hz : z ∈ c.roots
  · simp [Config.start,hz] at h
    simp [Config.start,h,hz]
  · simp [Config.start,hz] at h

variable [Field F] [Fintype V] [DecidableEq F]

theorem Exits.plain (e : Exits s) (a : c.Core s) (sp : c.Space s)
    (p : c.Virgin s y) : Exits (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have read : c.model.Readout s t s.A c.base s.vl := a.grow_read sp p _
  have prior := old_leaves read e (by intro z l; simp [t,discover,lower,prepare,l])
  have line : Leaves t [y,c.mate y] := by
    apply Leaves.line
    · simp [t,discover,lower,prepare,pair]
    · simp [t,discover,lower]
  apply Exits.of_leaves
  intro z
  change Leaves t (if z = c.mate y then s.path u ++ [y,c.mate y] else
    if z = y ∧ (none : Option V).isSome then s.path u ++ [c.mate y,y] else s.path z)
  split
  · exact (prior u).add line
  · simpa using prior z

theorem Exits.instant (e : Exits s) (a : c.Core s) (sp : c.Space s)
    (p : c.Virgin s y) (slot : c.model.vl s k i = some u)
    (hit : c.model.edge s u y = true) : Exits (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.discover s k u y true
  have read : c.model.Readout s t s.A c.base s.vl := a.grow_read sp p _
  have prior := old_leaves read e (by
    intro z l
    simp [t,discover,Config.instant,State.join,lower,State.pivot,prepare,l])
  have valid := a.instant_valid sp p slot hit
  have line : Leaves t [d.bud,d.tip] := by
    apply Leaves.line
    · exact State.joined _ _ _ _ _ valid.b valid.t
    · simp [t,discover,Config.instant,State.join,lower,State.pivot,d]
  have ly : t.labeled y = true := by simp [t,discover,Config.instant,State.join,lower]
  have lm : t.labeled (c.mate y) = true := by simp [t,discover,Config.instant,State.join,lower]
  apply Exits.of_leaves
  intro z
  change Leaves t (if z = c.mate y then (s.path u ++ [d.bud,d.tip]) ++ [y,c.mate y] else
    if z = y ∧ (some d.tip).isSome then (s.path u ++ [d.bud,d.tip]) ++ [c.mate y,y]
    else s.liftPath d z)
  split
  · exact ((prior u).add line).add (Leaves.closed (by simp [ly,lm]))
  · split
    · exact ((prior u).add line).add (Leaves.closed (by simp [ly,lm]))
    · exact Leaves.lift prior line z

def SimplePaths (s : State V F) := ∀ x, s.labeled x = true → (s.path x).Nodup

theorem BeforeStep.exits (tree : c.BeforeStep P) (p : SimplePaths s)
    (step : c.model.Mutation P s k t) (e : Exits s) : Exits t := by
  have a := tree.core _ step.ready.good
  have sp := tree.space _ step.ready.good
  cases step with
  | @grow i j u v scan _ _ slot inp un edge =>
    have fresh := (a.virgin inp un).1
    change Exits (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases c.model.edge s u (c.mate v)
    · exact e.plain a sp fresh
    · exact e.instant a sp fresh slot edge
  | @blossom h i j u v scan kh hh hi hj high low hit sep same =>
    obtain ⟨f,fork,r,branch⟩ := (tree.shape scan kh hh hi hj high low hit sep same).found
    have lx := (a.ord.slots _ _ _ high).1
    have ly := (a.ord.slots _ _ _ low).1
    change Exits (c.merge s k u v)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge fork]
      exact m.exits sp a r fork lx ly (p _ lx) (p _ ly) e
    · rw [reuse_eq eq fork]
      exact e.reuse a fork (p _ lx) (p _ ly)

theorem Invariant.exits (tree : c.Invariant P) (p : SimplePaths s)
    (step : c.model.Mutation P s k t) (e : Exits s) : Exits t :=
  tree.beforeStep.exits p step e

theorem SearchTree.exits (tree : c.SearchTree P) (p : SimplePaths s)
    (step : c.model.Mutation P s k t) (e : Exits s) : Exits t :=
  tree.inv.exits p step e

theorem SearchTree.with_exits (tree : c.SearchTree P) (simple : ∀ s, P s → SimplePaths s) :
    c.SearchTree (fun s => P s ∧ Exits s) where
  table s h := tree.table s h.1
  quiet s h := tree.quiet s h.1
  inheritBud _ _ _ _ h := tree.inheritBud h.1
  inv := {
    core := fun s h => tree.inv.core s h.1
    space := fun s h => tree.inv.space s h.1
    shape := fun {_ _ _ _ _ _ _} a => tree.inv.shape ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩
    safe := by
      intro s k t m
      have step : c.model.Mutation P s k t := by
        cases m with
        | grow a i j u v b e =>
          exact .grow ⟨a.good.1,a.fits,a.edge,a.free⟩ i j u v b e
        | blossom a kh hh i j u v b e h =>
          exact .blossom ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩ kh hh i j u v b e h
      exact ⟨tree.inv.safe step,tree.exits (simple _ step.ready.good) step m.ready.good.2⟩
  }

end UMP.HI.Config
