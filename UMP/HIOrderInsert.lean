import UMP.HIOrderReuse

/-! # A new bud has the joint as its parent -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s : State V F} {k h i j : ℕ} {x y g : V} {f : Fork V}

theorem BlockOrder.insert (a : c.BlockOrder s) (loc : c.Local s) (sp : c.Space s)
    (p : Forest s) (old : Origins s) (r : c.Route s x y f) (found : s.fork x y = some f)
    (m : c.NewArm s f g) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true)
    (tab : Maintained (c.insertArm s k x y f (c.step s f g)))
    (orig : Origins (c.insertArm s k x y f (c.step s f g))) :
    c.BlockOrder (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  let w := s.pivot d
  have reg : s.Register t k d.inside d.bud := m.register loc sp r
  have exn : c.Extension s t d := m.splice.extend
  have op : Model.Step3Local d (c.tree s) (c.tree t) := m.splice.step3
  have valid := m.valid loc.toCore sp
  have lb : s.labeled d.c = true := m.splice.anchor
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  apply a.register loc tab orig reg exn.keep
  · intro z h
    have oz : d.old z := valid.outside h
    change (s.known z || z == d.bud || z == d.tip) = s.known z ∧ s.redirect d z = s.parent z
    simp [State.redirect,oz.1,oz.2,h]
    rw [beq_eq_false_iff_ne.mpr oz.1,beq_eq_false_iff_ne.mpr oz.2]; simp
  intro z ins hz
  rw [FloorOK,floorRank,reg.rewrite ins,show t.parent d.bud = d.c from op.first]
  by_cases b : z = d.bud
  · subst z
    exact ⟨le_of_eq (congrArg (c.rank t) (show t.parent d.bud = d.c from op.first).symm),
      fun l => Bool.noConfusion (reg.bud.2.symm.trans l)⟩
  by_cases v : z = d.tip
  · subst z
    exact ⟨le_of_eq (congrArg (c.rank t) (show t.parent d.tip = d.c from op.second).symm),
      fun _ => exn.after⟩
  have oz : d.old z := ⟨b,v⟩
  have inner := (make_old oz).symm.trans ins
  have known := r.known _ inner
  have bound := a.joint loc.toCore p old lx ly found m.same inner
  constructor
  · change c.rank t d.c ≤ c.rank t (s.redirect d z)
    rw [State.redirect,ite_eq_right (not_or.mpr ⟨b,v⟩)]
    split
    · exact exn.after
    · exact exn.keep _ _ lb (loc.ord.pred _ known) (bound.trans (a.parent _))
  intro l
  have top : Path.At c.real (w.path x) h := ex ▸ loc.pivot_mass m.splice lx
  have bot : Path.At c.real (w.path y) (2*k+1-h) := ey ▸ loc.pivot_mass m.splice ly
  apply a.arriving loc.toCore tab r kh hh ly ey edge top bot exn.keep (fun _ h => exn.prior h)
    reg.keep known l lb bound
  intro miss
  have arr : arrivals s f z := ⟨m.entry _ inner miss,miss⟩
  have mem : z ∈ w.batch c f :=
    State.batch_mem.mpr ⟨arr.1,by simp [w,State.pivot,miss,v]⟩
  have lab : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  exact ⟨arr,r.after m.splice m.same rfl arr oz lab,
    (State.install_new (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).1⟩

end UMP.HI.Config
