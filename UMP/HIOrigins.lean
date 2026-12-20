import UMP.HIForestRun

/-!
# Roots and pending block names

Unknown vertices keep their original parent. Whenever a block name
becomes known, it is the one pending vertex of that block. These two
properties determine the non-root part of a walk and its first edge
after a fork.
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {c : Config V} {x y b : V} {f : Fork V}
  {k : ℕ} {P : State V F → Prop} {mask : V → Bool}

structure Origins (s : State V F) : Prop where
  root : ∀ z, s.known z = false → s.parent z = z
  name : ∀ z, s.known z = true → s.block z = z → s.labeled z = false

variable [DecidableEq V]

theorem Origins.start (c : Config V) (A : V → V → F) : Origins (c.start A) :=
  ⟨fun _ _ => rfl,fun _ h => by contradiction⟩

variable [Fintype V]

theorem Origins.register (a : Origins s) (r : s.Register t k mask b)
    (known : ∀ z, t.known z = (s.known z || mask z))
    (parent : ∀ z, mask z = false → t.parent z = s.parent z) : Origins t := by
  constructor
  · intro z hz
    rw [known,Bool.or_eq_false_iff] at hz
    exact (parent z hz.2).trans (a.root z hz.1)
  · intro z hz eq
    cases e : mask z with
    | true =>
      have name := (r.rewrite e).symm.trans eq
      rw [← name]
      exact r.bud.2
    | false =>
      have prior : s.known z = true := by simpa [known,e] using hz
      exact (r.outside z e ⟨prior,a.name z prior ((r.stay e).symm.trans eq)⟩).2

variable [Field F] [DecidableEq F]

theorem BeforeStep.origins (pre : c.BeforeStep P) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (forest : Forest s) (a : Origins s) : Origins t := by
  have ok := step.ready.good
  have loc := pre.table s ⟨ok,forest.tracked.table⟩
  have sp := pre.space s ok
  cases step with
  | @grow i j u v scan _ _ slot inp un hit =>
    have line := (loc.virgin inp un).1
    have lab := (loc.ord.slots _ _ _ slot).1
    change Origins (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases flag : c.model.edge s u (c.mate v) with
    | false =>
      constructor
      · intro z h
        simp [discover,lower,prepare] at h
        simp [discover,lower,prepare,h.2,a.root z h.1]
      · intro z h eq
        cases e : c.pair v z with
        | true =>
          have b : v = z := by simpa [discover,lower,prepare,e] using eq
          subst z
          have diff := ne _ (List.mem_of_getElem? inp)
          simp [discover,lower,prepare,diff.symm,(line.fresh _ (.inl rfl)).2]
        | false =>
          have prior : s.known z = true := by simpa [discover,lower,prepare,e] using h
          have old : s.block z = z := by simpa [discover,lower,prepare,e] using eq
          have out : z ≠ c.mate v := fun ex => Bool.noConfusion
            (e.symm.trans (pair_names.mpr (.inr ex)))
          simp [discover,lower,prepare,a.name _ prior old,out]
    | true =>
      let d := c.make s u v (c.pair v)
      apply a.register (immediate_register (k := k) (d := d) loc sp line rfl lab
        (edge_iff.mp hit) (edge_iff.mp flag))
      · intro z
        simp [instant,State.join,lower,State.pivot,prepare,d,make,Bool.or_assoc]
      · intro z h
        have off : d.inside z = false := h
        change (c.pair v z || z == d.bud || z == d.tip) = false at h
        simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
        change (c.prepare s u v).redirect d z = s.parent z
        simp [State.redirect,prepare,h.1.2,h.2,h.1.1,off]
  | @blossom h i j u v scan kh hh hi hj high low hit sep same =>
    obtain ⟨g,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low hit sep same).found
    change Origins (c.merge s k u v)
    by_cases eq : g.left = g.right
    · obtain ⟨w,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s g w
      apply a.register (m.register loc sp r)
      · intro z
        change (s.known z || z == d.bud || z == d.tip) =
          (s.known z || (g.inside s z || z == d.bud || z == d.tip))
        cases b : g.inside s z with
        | false => simp [Bool.or_assoc]
        | true => simp [r.known _ b]
      · intro z h
        have off : (g.inside s z || z == d.bud || z == d.tip) = false := h
        simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
        change s.redirect d z = s.parent z
        simp [State.redirect,off.1.2,off.2,show d.inside z = false from h]
    · have tr := forest.tracked
      have entry := forest.walks.entry forest.simple tr.dormant tr.names found
      have bud := tr.names.inherit_of_entry tr.exits tr.dormant forest.simple found eq r.known entry
      rw [reuse_eq eq found]
      apply a.register (bud.register _ _ _ _) _ (fun _ _ => rfl)
      intro z
      change s.known z = (s.known z || g.inside s z)
      cases b : g.inside s z with
      | false => simp
      | true => simp [r.known _ b]

end UMP.HI.Config
