import UMP.HIParentStage

/-! # The first-neighbor inequality after an ordinary pivot -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem ParentStage.insert (age : c.ParentStage s k) (loc : c.Local s) (sp : c.Space s)
    (r : c.Route s x y f) (m : c.NewArm s f g) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true)
    (tab : Maintained (c.insertArm s k x y f (c.step s f g)))
    (places : c.Locations (c.insertArm s k x y f (c.step s f g))) :
    let t := c.insertArm s k x y f (c.step s f g)
    c.ParentStage t k ∧ c.FirstOrder t := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  let w := s.pivot d
  have exn : c.Extension s t d := m.splice.extend
  have op : Model.Step3Local d (c.tree s) (c.tree t) := m.splice.step3
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  have kx := r.known _ r.left
  have le : c.height t d.c ≤ k := by
    have anc := (m.branch.ancestor x (m.splice.fresh _ lx) (m.inside r.left)).2
    rw [exn.prior exn.anchor]
    exact (loc.ord.monotone _ _ exn.anchor (loc.ord.pred x kx) anc).trans (age _ kx)
  have tip : c.height t d.tip ≤ k := by
    rw [exn.level _ (.inr rfl),exn.toSplice.level_tip,← exn.prior exn.anchor]
    exact le
  have bound : c.ParentStage t k := by
    intro z hz
    rcases op.known z hz with ⟨oz,old⟩|b|v
    · have eq : t.parent z = if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z :=
        op.redirect z oz old
      rw [eq]
      split
      · exact tip
      · exact (exn.prior (loc.ord.pred _ old)).trans_le (age _ old)
    · rw [b,show t.parent d.bud = d.c from op.first]
      exact le
    · rw [v,show t.parent d.tip = d.c from op.second]
      exact le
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
  exact ⟨bound,fun _ _ hx hy e => op.so1 loc.ord m.branch (m.valid loc.toCore sp)
    (bound.latest late tab places) hx hy e⟩

end UMP.HI.Config
