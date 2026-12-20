import UMP.HIConstructMerge

/-!
# Discharging PathUpdates for the concrete implementation

A geometry witness is a statement about the search paths *before*
Blossom. In particular the last-shared-block test computes the fork
used to build the new paths. The state invariant remains a parameter.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {f : Fork V} {k h i j : ℕ} {x y g : V}
  {P : State V F → Prop}

structure Geometry (c : Config V) (s : State V F) (x y : V) : Prop where
  found : ∃ f, s.fork x y = some f ∧ c.Route s x y f ∧
    (f.left = f.right → ∃ g, c.NewArm s f g)

theorem NewArm.merge (m : c.NewArm s f g) (found : s.fork x y = some f) :
    c.merge s k x y = c.insertArm s k x y f (c.step s f g) := by
  simp [Config.merge,found,m.same,m.first,step]

omit [DecidableEq F] in
theorem reuse_eq (diff : f.left ≠ f.right) (found : s.fork x y = some f) :
    c.merge s k x y = c.reuse s k x y f := by
  simp [merge,found,diff]

theorem Geometry.raised (a : c.Core s) (sp : c.Space s) (geom : c.Geometry s x y)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (hit : c.model.edge s x y = true) :
    ∃ w f, c.Raised s (c.merge s k x y) w k h x y f := by
  obtain ⟨f,found,r,branch⟩ := geom.found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    exact ⟨_,_,m.raised a sp r high low hit⟩
  · rw [reuse_eq eq found]
    exact ⟨_,_,a.reuse r (s.fork_spec found).1 eq high low⟩

/-- The search-tree obligations at actual guarded steps. There is no
obligation to verify the intermediate or post-move scan cursor or
to exhibit any post-move labels, heights or pivot entries. -/
structure Invariant (c : Config V) (P : State V F → Prop) : Prop where
  core : ∀ s, P s → c.Core s
  space : ∀ s, P s → c.Space s
  shape : ∀ {s k h i j u v}, c.model.Inspecting P k h i j s → k < h → h ≤ 2*k+1 →
    i < (c.model (F := F)).width → j < (c.model (F := F)).width → c.model.vl s h i = some u →
    c.model.vl s (2*k+1-h) j = some v → c.model.edge s u v = true →
    c.model.separate s u v = true → c.model.sameRoot s u v = true → c.Geometry s u v
  safe : ∀ {s k t}, c.model.Mutation P s k t → P t

/-- The three preconditions used in preservation proofs, before
closure of the invariant has been established. -/
structure BeforeStep (c : Config V) (P : State V F → Prop) : Prop where
  core : ∀ s, P s → c.Core s
  space : ∀ s, P s → c.Space s
  shape : ∀ {s k h i j u v}, c.model.Inspecting P k h i j s → k < h → h ≤ 2*k+1 →
    i < (c.model (F := F)).width → j < (c.model (F := F)).width → c.model.vl s h i = some u →
    c.model.vl s (2*k+1-h) j = some v → c.model.edge s u v = true →
    c.model.separate s u v = true → c.model.sameRoot s u v = true → c.Geometry s u v

theorem Invariant.beforeStep (a : c.Invariant P) : c.BeforeStep P :=
  ⟨a.core,a.space,a.shape⟩

theorem Invariant.paths (h : c.Invariant P) : c.model.PathUpdates F P c.base c.real where
  width := le_rfl
  grow := by
    intro s k i j u y g hi hj slot input unseen edge
    have a := h.core s g.good
    have sp := h.space s g.good
    have p := (a.virgin input unseen).1
    obtain ⟨paths,lo⟩ := a.lower_data sp (c.model.edge s u (c.mate y)) slot input unseen
    exact ⟨h.safe (.grow g hi hj slot input unseen edge),s.A,s.vl,paths,
      a.grow_read sp p _,lo,a.grow_op sp p slot edge⟩
  shrink := by
    intro s k high i j x y g kh hh hi hj hx hy hit sep same
    have geom := h.shape g kh hh hi hj hx hy hit sep same
    obtain ⟨w,f,m⟩ := geom.raised (h.core s g.good) (h.space s g.good) hx hy hit
    exact ⟨h.safe (.blossom g kh hh hi hj hx hy hit sep same),s.A,s.vl,
      w.armsPath f x y,c.tree s,arrivals s f,w.live (w.batch c f),m.read,m.arms,m.op⟩

theorem Invariant.scan (h : c.Invariant P) {A : V → V → F} (ok : P (c.start A)) (k : ℕ) :
    Ensures (c.model.Grown P k) (c.model.Hit P) (c.model.freeze k (c.start A)) := by
  have a := h.core _ ok
  have tab := a.readout (t := c.start A) (fun _ l => l) (fun _ _ e => e)
  exact h.paths.updates.law.freeze_spec ok
    ((Model.Bins.of_table tab.read a.good h.paths.width tab.input).fits a.bi tab.old) k

/-- Pending upper endpoints are active. In particular g has a
storage position before the new bud takes its place. -/
def PendingPool (s : State V F) :=
  ∀ x, s.known x = true → s.labeled x = false → x ∈ s.pool

omit [DecidableEq F] in
theorem Route.alloc_reuse (r : c.Route s x y f) (pool : PendingPool s) :
    let t := c.reuse s k x y f
    Allocate c.base s.vl s.pool t.vl t.pool := by
  refine ⟨.same,s.live (s.batch c f),fun z => Path.level c.real (s.armsPath f x y z),rfl,?_⟩
  intro z hz
  obtain ⟨arm,un⟩ := State.batch_mem.mp (List.mem_filter.mp hz).1
  exact pool z (r.known _ (f.contains s arm)) un

theorem NewArm.alloc (m : c.NewArm s f g) (a : c.Core s) (sp : c.Space s)
    (r : c.Route s x y f) (stock : c.Stock s) (pool : PendingPool s) :
    let t := c.insertArm s k x y f (c.step s f g)
    Allocate c.base s.vl s.pool t.vl t.pool := by
  let d := c.step s f g
  let w := s.pivot d
  have v := m.valid a sp
  have un := (a.ord.child m.branch v.old_g v.gone v.arc.symm).2.2
  have kg : s.known g = true := (m.branch.ancestor _ v.old_g v.gone).1
  have active := pool g kg (Bool.eq_false_iff.mpr un)
  have unused : ∀ p, g ∉ s.vl.bucket p := by
    intro p mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact un (a.ord.slots p i g hi).1
  refine ⟨.insert d active (stock.vacant _) (v.sideB.trans v.sideG.symm) unused,
    w.live (w.batch c f),fun z => Path.level c.real (w.armsPath f x y z),rfl,?_⟩
  intro z hz
  obtain ⟨mem,live⟩ := List.mem_filter.mp hz
  obtain ⟨arm,nl⟩ := State.batch_mem.mp mem
  change (s.labeled z || z == d.tip) = false at nl
  change (!(s.retired z || z == d.g)) = true at live
  have before := pool z (r.known _ (f.contains s arm)) (Bool.or_eq_false_iff.mp nl).1
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp at live; exact live.2,before⟩)

theorem Geometry.alloc (geom : c.Geometry s x y) (a : c.Core s) (sp : c.Space s)
    (stock : c.Stock s) (pool : PendingPool s) :
    let t := c.merge s k x y
    Allocate c.base s.vl s.pool t.vl t.pool := by
  obtain ⟨f,found,r,branch⟩ := geom.found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    exact m.alloc a sp r stock pool
  · rw [reuse_eq eq found]
    exact r.alloc_reuse pool

end UMP.HI.Config
