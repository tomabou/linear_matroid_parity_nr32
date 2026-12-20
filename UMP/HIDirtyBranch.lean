import UMP.HIDirtyGrowth

/-! # Growth of active labels through all four branches of HI -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem Ascent.instant (a : c.Ascent s) (loc : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (lab : s.labeled u = true)
    (lev : c.height s u = k) (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (edge : Adj s.A u y) (both : Adj s.A u (c.mate y))
    (bound : c.ParentStage (c.discover s k u y true) k) :
    c.Ascent (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp p rfl lab edge both
  have late : c.Later s t k d.tip := by
    intro z l miss ne
    have pair : z = c.mate y ∨ z = y := by
      simpa [t,Config.instant,State.join,lower,State.pivot,prepare,miss,ne] using l
    have pre : Path.At c.real (s.path u) k := lev ▸ loc.mass _ lab
    have paths := pre.immediate (sp.dummy (!c.base u)) (sp.dummy (c.base u)) ry rm
    change k < Path.level c.real (t.path z)
    simp only [t,Config.instant,State.join,lower,d,make]
    split
    · rw [paths.1.level]; exact Nat.lt_succ_self _
    · next nm =>
      rw [ite_eq_left (And.intro (pair.resolve_left nm)
        (show (some (c.reserve s.used (c.base u))).isSome = true from rfl)),paths.2.level]
      exact Nat.lt_succ_self _

  apply a.pivot data bound late
  intro z l hz
  obtain ⟨ny,nm⟩ := p.away (.inl l)
  have off : d.inside z = false :=
    (make_old (data.extension.fresh z l)).trans (by simp [pair,ny,nm])
  obtain ⟨eq,par⟩ := data.external _ off
  have old := eq.symm.trans hz
  rw [par]
  exact ⟨old,data.extension.prior (loc.ord.pred z old)⟩

theorem Ascent.insert (a : c.Ascent s) (loc : c.Local s) (sp : c.Space s)
    (r : c.Route s x y f) (m : c.NewArm s f g) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true)
    (bound : c.ParentStage (c.insertArm s k x y f (c.step s f g)) k)
    (quiet : s.Quiet) : c.Ascent (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  let w := s.pivot d
  have exn : c.Extension s t d := m.splice.extend
  have op : Model.Step3Local d (c.tree s) (c.tree t) := m.splice.step3
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  have late : c.Later s t k d.tip := by
    intro z lab miss ne
    have mem : z ∈ w.batch c f := by
      change (w.labeled z || (w.batch c f).contains z) = true at lab
      have off : w.labeled z = false := by simp [w,State.pivot,miss,ne]
      simpa [off] using lab
    have arr : arrivals s f z := ⟨(State.batch_mem.mp mem).1,miss⟩
    have oz : d.old z := sp.old (.inr (r.known _ (f.contains _ arr.1)))
    have top : Path.At c.real (w.path x) h := ex ▸ loc.pivot_mass m.splice lx
    have bot : Path.At c.real (w.path y) (2*k+1-h) := ey ▸ loc.pivot_mass m.splice ly
    have chosenLab : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
    exact r.later loc.toCore kh hh ly ey edge arr top bot
      (r.after m.splice m.same rfl arr oz chosenLab)
      (State.install_new (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).1

  apply a.pivot (m.pivot_data loc sp r quiet) bound late
  intro z l hz
  obtain ⟨b,v⟩ := exn.fresh z l
  have old : s.known z = true := by
    change (s.known z || z == d.bud || z == d.tip) = true at hz
    simpa [b,v] using hz
  refine ⟨old,?_⟩
  have eq : t.parent z = if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z :=
    op.redirect z ⟨b,v⟩ old
  rw [eq]
  split
  · next h => rw [h.2,exn.level _ (.inr rfl),exn.toSplice.level_tip]
  · exact exn.prior (loc.ord.pred _ old)

theorem Ascent.reuse (a : c.Ascent s) (loc : c.Local s) (r : c.Route s x y f)
    (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true)
    (bound : c.ParentStage (c.reuse s k x y f) k) : c.Ascent (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have stable (u : V) (l : s.labeled u = true) :
      c.height t u = c.height s u ∧ t.pos u = s.pos u := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) l)
    exact ⟨congrArg (Path.level c.real) path,pos⟩

  intro z hz l active
  change t.labeled z = true at l
  change c.height t (s.parent z) < c.height t z
  cases seen : s.labeled z with
  | true =>
    have old : s.known z = true := hz
    rw [(stable (s.parent z) (loc.ord.pred _ old)).1,(stable z seen).1]
    apply a z old seen
    intro quiet
    apply active
    intro w e
    have eq := quiet w e
    change (if f.inside s z then s.bud f.left else s.block z) =
      (if f.inside s w then s.bud f.left else s.block w)
    rw [f.whole s eq,eq]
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

    exact (bound z hz).trans_lt later

end UMP.HI.Config
