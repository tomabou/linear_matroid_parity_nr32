import UMP.HIStageBounds

/-! # Parents at or below the current stage and fresh labels above it -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

def ParentStage (c : Config V) (s : State V F) (k : ℕ) :=
  ∀ x, s.known x = true → c.height s (s.parent x) ≤ k

def Later (c : Config V) (s t : State V F) (k : ℕ) (tip : V) :=
  ∀ y, t.labeled y = true → s.labeled y = false → y ≠ tip → k < c.height t y

omit [DecidableEq V] [Field F] [Fintype V] [DecidableEq F] in
theorem ParentStage.latest (age : c.ParentStage t k) (late : c.Later s t k u)
    (tab : Maintained t) (loc : c.Locations t) : Model.Latest (c.tree s) (c.tree t) u := by
  intro y ly ny ne x hx
  exact rank_lower tab.budget (loc.parent _ hx) ly
    ((age x hx).trans_lt (late y ly (Bool.eq_false_iff.mpr ny) ne))

theorem Route.later {w : State V F} (r : c.Route s x y f) (core : c.Core s)
    (kh : k < h) (_hh : h ≤ 2*k+1)
    (ly : s.labeled y = true) (ey : c.height s y = 2*k+1-h)
    (edge : c.model.edge s x y = true) (arr : arrivals s f z)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (pre : split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)))
    (path : t.path z = w.armsPath f x y z) : k < c.height t z := by
  have lab := core.ord.pred _ (r.known _ (f.contains s arr.1))
  have age : c.height s (s.parent z) ≤ c.height s y :=
    core.ord.monotone _ _ lab ly (r.parentLow core ly edge arr)
  obtain ⟨a,b,eq,fr,m⟩ := pre
  rw [height,path]
  by_cases top : z ∈ f.high
  · simp only [chosen,top,ite_true] at eq
    rw [eq] at high
    simp only [State.armsPath,top,ite_true,eq]
    have := (Path.Turn.of_split fr m high low).upper.2
    omega
  · simp only [chosen,ite_eq_right top] at eq
    rw [eq] at low
    simp only [State.armsPath,ite_eq_right top,eq]
    have := (Path.Turn.of_split fr m low high).upper.2
    omega

theorem ParentStage.reuse (age : c.ParentStage s k) (loc : c.Local s)
    (r : c.Route s x y f) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true) (tab : Maintained (c.reuse s k x y f))
    (places : c.Locations (c.reuse s k x y f)) :
    c.ParentStage (c.reuse s k x y f) k ∧ c.FirstOrder (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have stable (u : V) (l : s.labeled u = true) :
      c.height t u = c.height s u ∧ t.pos u = s.pos u := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) l)
    exact ⟨congrArg (Path.level c.real) path,pos⟩
  have bound : c.ParentStage t k := fun z hz =>
    (stable _ (loc.ord.pred z hz)).1.trans_le (age _ hz)
  refine ⟨bound,?_⟩
  intro u z hu l e
  have lp : s.labeled (s.parent u) = true := loc.ord.pred u hu
  cases seen : s.labeled z with
  | true =>
    have old : c.rank s (s.parent u) ≤ c.rank s z := loc.ord.so1 _ _ hu seen e
    change c.rank t (s.parent u) ≤ c.rank t z
    rw [rank_le (tab.budget (s.parent u) (places.parent _ hu)).le (tab.budget _ l).le,
      (stable _ lp).1,(stable _ seen).1,(stable _ lp).2,(stable _ seen).2]
    exact (rank_le (loc.budget _ lp).le (loc.budget _ seen).le).mp old
  | false =>
    have mem : z ∈ s.batch c f := by
      change (s.labeled z || (s.batch c f).contains z) = true at l
      simpa [seen] using l
    obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
    obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
    have arr : arrivals s f z := State.batch_mem.mp mem
    have top : Path.At c.real (s.path x) h := ex ▸ loc.mass _ lx
    have bot : Path.At c.real (s.path y) (2*k+1-h) := ey ▸ loc.mass _ ly
    have later := r.later (t := t) loc.toCore kh hh ly ey edge arr top bot (r.before arr)
      (State.install_new (c := c) (paths := s.armsPath f x y) (ret := none) mem).1
    exact rank_lower tab.budget (places.parent _ hu) l ((bound u hu).trans_lt later)

end UMP.HI.Config
