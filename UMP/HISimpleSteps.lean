import UMP.HISimpleArms

/-!
# Prove path simplicity along the actual HI scan

The low-arm hypothesis is local to a fork of two labeled vertices
in an old state with simple paths. The initial state, all Grow steps
and the handling of both arms in the post-state are discharged here.
-/

namespace UMP.HI.Config
open Model
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}

def LowApart (c : Config V) (P : State V F → Prop) :=
  ∀ ⦃s x y f⦄, P s → SimplePaths s → s.labeled x = true → s.labeled y = true →
    s.fork x y = some f → c.Route s x y f → ∀ v ∈ f.low, v ∉ s.path x

theorem BeforeStep.preserveSimpleAt (a : c.BeforeStep P) (low : ∀ ⦃x y f⦄, s.labeled x = true → s.labeled y = true →
      s.fork x y = some f → c.Route s x y f → ∀ v ∈ f.low, v ∉ s.path x)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (localTable : Maintained s) (p : SimplePaths s) :
    SimplePaths t := by
  have ok := step.ready.good
  have core := a.table s ⟨ok,localTable⟩
  have sp := a.space _ ok
  cases step with
  | grow _ _ _ slot inp un hit =>
    exact p.discover core sp (core.virgin inp un).1
      (ne _ (List.mem_of_getElem? inp)) (core.ord.slots _ _ _ slot).1 hit
  | @blossom h i j x y scan kh hh hi hj high lower hit sep same =>
    obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high lower hit sep same).found
    have lx := (core.ord.slots _ _ _ high).1
    have ly := (core.ord.slots _ _ _ lower).1
    have apart := low lx ly found r
    change SimplePaths (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact m.simple core sp p r found lx ly apart
    · rw [reuse_eq eq found]
      exact p.install (c := c) p found lx ly lx ly apart
        (fun _ _ _ _ m => m) (fun _ _ => rfl) none

theorem Invariant.preserveSimple (a : c.Invariant P) (low : c.LowApart P)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (localTable : Maintained s) (p : SimplePaths s) :
    SimplePaths t :=
  a.beforeStep.preserveSimpleAt (fun {_ _ _} => low step.ready.good p) ne step localTable p

theorem Invariant.withSimple (a : c.Invariant P) (low : c.LowApart P)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) :
    c.Invariant (fun s => P s ∧ Maintained s ∧ SimplePaths s) where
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
    obtain ⟨h,p⟩ := m.ready.good.2
    exact ⟨a.safe step,a.maintain step h,a.preserveSimple low ne step h p⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r a N : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

/-- The stop certificate with no assumption of simplicity on all reached
states and no external local table or inherited bud certificates. -/
theorem metered_from_arms (hs : Independent A s)
    {P : State (Vertex n r (N+1)) F → Prop}
    (inv : (setup s (Blocks.active A s) N).Invariant P)
    (low : (setup s (Blocks.active A s) N).LowApart P)
    (entries : (setup s (Blocks.active A s) N).Entries P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N))) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have tree := (inv.withSimple low ne).fromEntries (fun _ h => h.2.2)
    (fun {_ _ _ _} h => entries h.1)
  obtain ⟨eq,cost,res⟩ := metered_simple hs tree (fun _ h => h.1.1.2.2)
    ⟨⟨⟨ok,.start _ _,(simple_start _ _).nd⟩,.start _ _⟩,quiet_start _ _⟩ k
  refine ⟨eq,cost,?_⟩
  cases e : (execute A s N k).1 with
  | done t => rwa [e] at res
  | hit t j x y =>
    rw [e] at res
    exact ⟨res.1.1.1.1,res.2⟩

theorem fastStep_from_arms (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (inv : (setup s (Blocks.active A s) (2*n+r)).Invariant P)
    (low : (setup s (Blocks.active A s) (2*n+r)).LowApart P)
    (entries : (setup s (Blocks.active A s) (2*n+r)).Entries P)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_from_entries ha hs (inv.withSimple low (fun y hy => (setup_lines.distinct y hy).symm))
    (fun _ h => h.2.2) (fun {_ _ _ _} h => entries h.1)
    ⟨ok,.start _ _,(simple_start _ _).nd⟩

end UMP.HI.Reverse
