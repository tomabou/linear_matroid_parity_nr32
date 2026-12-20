import UMP.HIWalkExtend

/-!
# Derive parent links for ordinary and immediate Grow
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s : State V F} {c : Config V} {k : ℕ} {u y : V}

theorem Walks.discover (a : Walks s) (core : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true) (flag : Bool) :
    Walks (c.discover s k u y flag) := by
  let d := c.make s u y (c.pair y)
  have away : ∀ x, s.labeled x = true → ∀ v ∈ s.path x,
      c.pair y v = false ∧ d.old v ∧ d.inside v = false := by
    intro x hx v hv
    have n := line.away (core.paths _ hx _ hv).symm
    have o : d.old v := core.fresh sp hx hv
    have h : c.pair y v = false := by simp [pair,n.1,n.2]
    refine ⟨h,o,?_⟩
    change (c.pair y v || v == d.bud || v == d.tip) = false
    simp [h,beq_eq_false_iff_ne.mpr o.1,beq_eq_false_iff_ne.mpr o.2]
  let t := c.discover s k u y flag
  have keep (x : V) (hx : s.labeled x = true) : Track t (s.path x) x := by
    apply (a.track hx).keep
    intro v hv
    obtain ⟨h,o,i⟩ := away x hx v hv
    cases flag
    · simp [t,Config.discover,lower,prepare,h]
    · change ((if d.inside v then d.bud else (c.prepare s u y).block v) = _ ∧
        (c.prepare s u y).redirect d v = _ ∧
        ((c.prepare s u y).known v || v == d.bud || v == d.tip) = _)
      simp [State.redirect,prepare,h,i,o.1,o.2,beq_eq_false_iff_ne.mpr o.1,beq_eq_false_iff_ne.mpr o.2]
  apply walks_of_track
  intro x hx
  cases flag with
  | false =>
    change (s.labeled x || x == c.mate y || (x == y && false)) = true at hx
    change Track t (if x = c.mate y then s.path u ++ [y,c.mate y]
      else if x = y ∧ (none : Option V).isSome then s.path u ++ [c.mate y,y] else s.path x) x
    by_cases e : x = c.mate y
    · subst x
      rw [ite_eq_left rfl]
      apply (keep u lab).pair
      · exact .inr (by simp [t,Config.discover,lower,prepare,pair])
      · exact .inl (by simp [t,Config.discover,lower,prepare,pair])
    · simpa [e] using keep x (by simpa [e] using hx)
  | true =>
    have tip : Track t (s.path u ++ [d.bud,d.tip]) d.tip := by
      apply (keep u lab).pair
      · right
        change (if d.inside d.bud then d.bud else _) = d.bud ∧
          (c.prepare s u y).redirect d d.bud = u
        simp [State.redirect,d,make]
      · left
        change (if d.inside d.bud then d.bud else _) = (if d.inside d.tip then d.bud else _)
        simp [d,make]
    have ty : t.block d.tip = t.block y := by simp [t,Config.discover,instant,State.join,d,make,pair]
    have tm : t.block d.tip = t.block (c.mate y) := by simp [t,Config.discover,instant,State.join,d,make,pair]
    change (s.labeled x || x == d.tip || x == c.mate y || (x == y && true)) = true at hx
    change Track t (if x = c.mate y then s.path u ++ [d.bud,d.tip] ++ [y,c.mate y]
      else if x = y ∧ (some d.tip).isSome then s.path u ++ [d.bud,d.tip] ++ [c.mate y,y]
      else (c.prepare s u y).liftPath d x) x
    split
    · next e => subst x; exact tip.pair (.inl ty) (.inl (ty.symm.trans tm))
    · next ne =>
      split
      · next e =>
        rw [e.1]
        exact tip.pair (.inl tm) (.inl (tm.symm.trans ty))
      · next h =>
        by_cases eq : x = d.tip
        · subst x
          simpa [State.liftPath,prepare,d,make] using tip
        have hx' : s.labeled x = true := by
          simp [ne,eq] at hx
          simp at h
          exact hx.resolve_right h
        have miss : (s.path x).any d.inside = false := by
          simp only [List.any_eq_false]
          exact fun v hv => Bool.eq_false_iff.mp (away x hx' v hv).2.2
        simpa [State.liftPath,prepare,eq,miss] using keep x hx'

end UMP.HI.Config
