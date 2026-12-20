import UMP.HIWalkPivot

/-!
# The ordinary Blossom insertion has exactly one entry vertex
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s : State V F} {c : Config V} {x y z g : V} {f : Fork V} {k h i : ℕ}

theorem NewArm.walks (m : c.NewArm s f g) (a : Walks s) (p : SimplePaths s)
    (core : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (fork : s.fork x y = some f) (high : c.model.vl s h i = some x)
    (ly : s.labeled y = true) (edge : c.model.edge s x y = true) :
    Walks (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  have lx := (core.ord.slots _ _ _ high).1
  have gate : Gate s (f.inside s) d.c := by
    refine ⟨m.out,?_,?_⟩
    · intro z hz
      exact Bool.eq_false_iff.mpr fun e => Bool.noConfusion (hz.symm.trans (r.known z e))
    · intro u v e out inside
      have h := (a.cross p fork lx ly e out inside).2.2
      exact (h.resolve_right (fun a => a.2 m.same)).1
  have put (z : V) (hz : d.inside z = true) : t.block z = d.bud := by
    simp [t,insertArm,State.join,hz]
  have stay (z : V) (hz : d.inside z = false) : t.block z = s.block z ∧
      t.parent z = s.parent z ∧ t.known z = s.known z := by
    have off : (f.inside s z || z == d.bud || z == d.tip) = false := hz
    simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    simp [t,insertArm,State.join,State.install,State.pivot,State.redirect,hz,off.1.2,off.2,
      beq_eq_false_iff_ne.mpr off.1.2,beq_eq_false_iff_ne.mpr off.2]
  have old (v : V) (lv : s.labeled v = true) (z : V) (hz : z ∈ s.path v) :
      d.inside z = f.inside s z := by
    have e : d.old z := core.fresh sp lv hz
    change (f.inside s z || z == d.bud || z == d.tip) = _
    simp [beq_eq_false_iff_ne.mpr e.1,beq_eq_false_iff_ne.mpr e.2]
  have tip := put d.tip (by simp [d,make])
  have bud := put d.bud (by simp [d,make])
  have first : Link t d.c d.bud := by
    right
    refine ⟨bud,?_⟩
    change s.redirect d d.bud = d.c
    simp [State.redirect]
  have prev : ∀ z, w.labeled z = true → Track t (w.path z) z :=
    gate.lift m.splice a p (fun _ _ e => f.whole s e) old stay put first
      (.inl (bud.trans tip.symm)) tip
  have lab : ∀ z, s.labeled z = true → w.labeled z = true := by
    intro z l
    simp [w,State.pivot,l]
  have tx := put x (m.inside r.left)
  have ty := put y (m.inside (f.contains s (List.mem_append_right _ (m.low core.toCore r high edge))))
  refine walks_install (c := c) p fork lx ly (lab _ lx) (lab _ ly) prev ?_ (tx.trans ty.symm)
    (fun _ e => (put _ (m.inside (f.contains s e))).trans tx.symm)
    (fun _ => rfl) (fun _ => rfl)
  intro z hz
  obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
  have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
  exact m.tail sp r n (by unfold chosen; split <;> assumption)

end UMP.HI.Config
