import UMP.HIBoundaryMerge

/-! # Isolating the first-neighbor order condition in the guarded search -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {s t : State V F} {c : Config V}
  {k : ℕ} {P : State V F → Prop} {A : V → V → F}

def FirstOrder (c : Config V) (s : State V F) :=
  ∀ x y, s.known x = true → s.labeled y = true → Adj s.A x y →
    c.rank s (s.parent x) ≤ c.rank s y

variable [Fintype V] [DecidableEq F]

structure LabelState (c : Config V) (s : State V F) : Prop where
  good : s.vl.Good c.base
  bi : Bipartite c.base s.A
  single : ∀ x, s.known x = false → ∀ y, s.block y = s.block x → y = x
  pairs : ∀ x ∈ c.input, s.known x = false → s.labeled x = false →
    c.Virgin s x ∧ c.mate x ∈ c.input ∧ c.base (c.mate x) = c.base x ∧
    c.real x = true ∧ c.real (c.mate x) = true
  entry : Entry s
  levels : c.Levels s
  places : c.Locations s
  boundary : Boundary s

theorem Seed.labels (a : c.Seed A) : c.LabelState (c.start A) :=
  ⟨a.table.good,a.table.bi,a.table.single,a.table.pairs,.start _ _,a.levels,
    .start _ _,a.table.toCore.boundary⟩

theorem LabelState.core (b : c.LabelState s) (f : Forest s) (first : c.FirstOrder s) :
    c.Core s := by
  have lim := f.tracked.table.budget
  refine ⟨b.good,b.bi,?_,b.single,b.pairs,fun x l => (b.levels _ l).1⟩
  exact ⟨fun p i x hx => b.places.slots p x (VL.member hx), b.places.parent,
    fun x y lx ly eq => b.places.pos.rank lim (c := c) lx ly eq,
    fun x y lx ly e => lim.monotone (c := c) lx ly e,first,
    fun x h sep => b.boundary.so2 x h (bne_iff_ne.mp sep),
    fun x h up sep => b.boundary.entry x h up (bne_iff_ne.mp sep)⟩

theorem BeforeStep.labels (pre : c.BeforeStep P) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y)
    (step : c.model.Mutation P s k t) (f : Forest s) (b : c.LabelState s) : c.LabelState t := by
  obtain ⟨q,bi⟩ := pre.queue step
  have single := (pre.retains step f).single (pre.maintain step f.tracked.table) b.single
  exact ⟨q,bi,single,pre.pairs bank inv step,pre.entry step f b.entry,pre.levels step f b.levels,
    pre.locations step f b.places,pre.boundary ne step f⟩

structure ForkRanks (c : Config V) (s : State V F) (x y : V) (f : Fork V) : Prop where
  strict : f.left = f.right → x ≠ f.left
  ancestor : ∀ z, arrivals s f z →
    c.rank s (s.parent z) ≤ c.rank s (s.parent x) ∨ c.rank s (s.parent z) ≤ c.rank s y
  joint : f.left = f.right → ∀ z, f.inside s z = true →
    c.rank s f.left ≤ c.rank s (s.parent z)

theorem LabelState.arms {x y : V} {f : Fork V} (b : c.LabelState s)
    (core : c.Core s) (p : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (d : c.ForkRanks s x y f) : c.ArmData s x y f ∧ (f.left = f.right → c.Joint s f) := by
  have known := old.known core p lx ly found
  refine ⟨⟨d.strict,d.ancestor,b.levels.color,?_,?_⟩,fun eq => ⟨d.joint eq,?_⟩⟩
  · exact fun z h => b.entry.edge z ⟨known _ (f.contains _ h.1),h.2⟩
  · intro z arr
    obtain ⟨tail,h,fr,pre⟩ := b.entry.decompose p old lx ly found known arr
    exact ⟨_,tail,h,fr,core.mass _ (core.ord.pred _ (known _ (f.contains _ arr.1))),pre⟩
  · exact fun _ l hit => b.entry.cross p old lx ly found eq known l hit

end UMP.HI.Config
