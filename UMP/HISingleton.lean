import UMP.HIQueueState

/-! # Unknown vertices stay singleton blocks -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}

def Retains (s t : State V F) :=
  (∀ z, s.known z = true → t.known z = true) ∧
  (∀ z, t.block z = s.block z ∨ t.known (t.block z) = true)

omit [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] in
theorem Retains.single (r : Retains s t) (fixed : Maintained t)
    (before : ∀ x, s.known x = false → ∀ y, s.block y = s.block x → y = x)
    (x : V) (hx : t.known x = false) (y : V) (e : t.block y = t.block x) : y = x := by
  have n : s.known x = false :=
    Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hx.symm.trans (r.1 x h))
  have old (z : V) (eq : t.block z = t.block x) : t.block z = s.block z :=
    (r.2 z).resolve_right fun h => by rw [eq,fixed.fixed x hx,hx] at h; contradiction
  exact before x n y ((old y e).symm.trans (e.trans (old x rfl)))

omit [DecidableEq F] in
theorem retains_grow (u y : V) (flag : Bool) : Retains s (c.discover s k u y flag) := by
  constructor
  · intro z h
    cases flag <;> simp [discover,instant,lower,State.join,State.pivot,prepare,h]
  · intro z
    cases flag with
    | false =>
      by_cases b : c.pair y z = true
      · right
        simp [discover,lower,prepare,b,show c.pair y y = true by simp [pair]]
      · left
        simp [discover,lower,prepare,b]
    | true =>
      let d := c.make s u y (c.pair y)
      cases b : d.inside z with
      | false =>
        have off : c.pair y z = false :=
          (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp b).1).1
        left
        change (if d.inside z then d.bud else (c.prepare s u y).block z) = _
        simp [b,prepare,off]
      | true =>
        right
        have eq : (c.discover s k u y true).block z = d.bud := ite_eq_left b
        rw [eq]
        change (_ || d.bud == d.bud || _) = true
        simp

theorem BeforeStep.retains (pre : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) : Retains s t := by
  cases step with
  | grow => exact retains_grow _ _ _
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Retains s (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      constructor
      · intro z h
        simp [insertArm,State.join,State.install,State.pivot,h]
      · intro z
        cases b : d.inside z with
        | false =>
          left
          exact ite_eq_right (Bool.eq_false_iff.mp b)
        | true =>
          right
          have e : (c.insertArm s k x y f d).block z = d.bud := ite_eq_left b
          rw [e]
          change (_ || d.bud == d.bud || _) = true
          simp
    · rw [reuse_eq eq found]
      have tr := p.tracked
      have bud := (tr.names.two _ _ (tr.exits.last found) (tr.exits.right found)
        eq (s.fork_spec found).1).2
      refine ⟨fun _ h => h,?_⟩
      intro z
      change (if f.inside s z then s.bud f.left else s.block z) = s.block z ∨
        s.known (if f.inside s z then s.bud f.left else s.block z) = true
      split
      · exact .inr bud.1
      · exact .inl rfl

end UMP.HI.Config
