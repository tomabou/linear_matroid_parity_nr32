import UMP.HIEntrySplice

/-! # Pending entries after the numerical pivot and the new upper paths -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s : State V F} {c : Config V} {k : ℕ} {f : Fork V} {x y g : V}

theorem NewArm.entries (m : c.NewArm s f g) (e : Entry s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (found : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true) :
    Entry (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  have reg : s.Register t k d.inside d.bud := m.register loc sp r
  have valid : d.Valid c.base s.A := m.valid loc.toCore sp
  have gate : Gate s (f.inside s) d.c := p.gate lx ly found m.same r.known
  have old (v : V) (lv : s.labeled v = true) (z : V) (hz : z ∈ s.path v) :
      d.inside z = f.inside s z := make_old (loc.fresh sp lv hz)
  have keep (z : V) (hz : w.labeled z = true) : t.path z = w.path z := by
    change (if z ∈ w.batch c f then _ else w.path z) = _
    rw [ite_eq_right (by simp [State.batch_mem,hz])]
  have lab (z : V) (l : s.labeled z = true) : w.labeled z = true := by
    simp [w,State.pivot,l]
  have prior (z : V) (hz : Pending t z) (ne : z ≠ d.bud) :
      Pending s z ∧ t.parent z = s.parent z ∧ d.inside z = false := by
    have out : d.inside z = false := Bool.eq_false_iff.mpr fun h =>
      Bool.noConfusion (hz.2.symm.trans (reg.assign z h ne))
    have o := valid.outside out
    have h : (s.known z || z == d.bud || z == d.tip) = true := hz.1
    have known : s.known z = true := by simpa [o.1,o.2] using h
    have un : s.labeled z = false := Bool.eq_false_iff.mpr fun l =>
      Bool.noConfusion (hz.2.symm.trans (reg.keep _ l))
    refine ⟨⟨known,un⟩,?_,out⟩
    change s.redirect d z = _
    simp [State.redirect,o.1,o.2,out]
  have anchor : t.parent d.bud = d.c := by
    change s.redirect d d.bud = _
    simp [State.redirect]
  have root : t.path d.c = s.path d.c := by
    have l := m.splice.anchor
    have miss : (s.path d.c).any d.inside = false := by
      apply List.any_eq_false.mpr
      intro v hv
      exact Bool.eq_false_iff.mp ((old d.c l v hv).trans
        (gate.anchor (p.walks.track l) (p.simple _ l) v hv))
    rw [keep _ (lab _ l)]
    change s.liftPath d d.c = _
    simp [State.liftPath,valid.old_c.2,miss]
  have prev (v : V) (lv : w.labeled v = true) : Via t (w.path v) := by
    intro z hz mem
    by_cases eq : z = d.bud
    · subst z
      rw [anchor,root]
      change d.bud ∈ s.liftPath d v at mem
      change ∃ l, s.liftPath d v = _ ++ d.bud :: l
      unfold State.liftPath at mem ⊢
      split
      · exact ⟨[d.tip],by simp⟩
      · next ne =>
        split
        · exact ⟨d.tip :: suffix (s.path v) d.c,by simp [Path.splice]⟩
        · next miss =>
          rw [ite_eq_right ne,ite_eq_right miss] at mem
          exact (miss (List.any_eq_true.mpr ⟨_,mem,valid.b⟩)).elim
    obtain ⟨pending,par,out⟩ := prior z hz eq
    have lp : s.labeled (s.parent z) = true := loc.ord.pred _ pending.1
    rw [par,keep _ (lab _ lp)]
    by_cases tip : v = d.tip
    · subst v
      have o := valid.outside out
      have h : z ∈ s.path d.c := by
        change z ∈ s.liftPath d d.tip at mem
        simpa [State.liftPath,o.1,o.2] using mem
      obtain ⟨l,prefixEq⟩ := e.path _ m.splice.anchor z pending h
      change s.path d.c = s.path (s.parent z) ++ z :: l at prefixEq
      have miss : (s.path (s.parent z)).any d.inside = false := by
        apply List.any_eq_false.mpr
        intro b hb
        have mem' : b ∈ s.path d.c := by rw [prefixEq]; exact List.mem_append_left _ hb
        exact Bool.eq_false_iff.mp ((old _ m.splice.anchor b mem').trans
          (gate.anchor (p.walks.track m.splice.anchor) (p.simple _ m.splice.anchor) b mem'))
      refine ⟨l ++ [d.bud,d.tip],?_⟩
      change s.liftPath d d.tip = s.liftPath d (s.parent z) ++ _
      have np : s.parent z ≠ d.tip := (m.splice.fresh _ lp).2
      simp [State.liftPath,miss,np,prefixEq]
    have l : s.labeled v = true := by simpa [w,State.pivot,tip] using lv
    have priorMem := m.splice.old_mem l (valid.outside out) mem
    obtain ⟨b,h⟩ := e.path _ l z pending priorMem
    exact m.splice.sync (gate.first m.splice old p) l lp out h
  change Entry t
  constructor
  · intro z hz
    by_cases b : z = d.bud
    · rw [b,anchor]
      exact valid.links.1.symm
    obtain ⟨pend,par,out⟩ := prior z hz b
    rw [par]
    have adj := e.edge z pend
    change Adj (d.after s.A) z (s.parent z)
    by_contra gone
    rcases Step2.removed adj gone valid with wrong|cause
    · exact Bool.noConfusion (out.symm.trans wrong.1)
    exact (loc.ord.child m.branch (valid.old_of_adj adj.symm) cause.1
      cause.2.2.1).2.2 (loc.ord.pred _ pend.1)
  · refine Via.install (c := c) (f := f) prev (lab _ lx) (lab _ ly)
      (fun _ h => installed h) (fun _ => rfl) (fun _ => rfl) ?_
    intro z hz
    obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
    have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
    have l : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
    exact (m.tail sp r n l).symm ▸ old_tail found (p.simple _ lx) (p.simple _ ly) arm

end UMP.HI.Config
