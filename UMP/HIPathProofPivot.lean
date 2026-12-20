import UMP.HIPathProofGrow

/-! # Preservation of paired path edges under a blossom pivot

Every deleted old edge has an inside endpoint that is a pending child
of the anchor. The pending prefix invariant forces that child to be the
first vertex after the anchor. Hence no pair in the remaining suffix
can be deleted.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

theorem Wired.pivot (a : Wired s) (ent : Entry s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (found : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (m : c.NewArm s f g) : Wired (s.pivot (c.step s f g)) := by
  let d := c.step s f g
  have gate : Gate s (f.inside s) d.c := p.gate lx ly found m.same r.known
  have old (v : V) (lv : s.labeled v = true) (z : V) (hz : z ∈ s.path v) :
      d.inside z = f.inside s z := make_old (loc.fresh sp lv hz)
  have valid : d.Valid c.base s.A := m.valid loc.toCore sp
  have lc : s.labeled d.c = true := m.splice.anchor
  have miss : (s.path d.c).any d.inside = false := by
    apply List.any_eq_false.mpr
    intro v hv
    exact Bool.eq_false_iff.mp ((old _ lc v hv).trans
      (gate.anchor (p.walks.track lc) (p.simple _ lc) v hv))
  have anchor := (a _ lc).away miss valid
  have tip := anchor.grow (z := d.tip) valid.links.1
  intro v hv
  change (s.labeled v || v == d.tip) = true at hv
  change OpenRoute (d.after s.A) (s.liftPath d v) v
  by_cases eq : v = d.tip
  · subst v; simpa only [State.liftPath,ite_true] using tip
  have lv : s.labeled v = true := by simpa [eq] using hv
  simp only [State.liftPath,ite_eq_right eq]
  split
  · next met =>
    obtain ⟨z,b,hs,inside⟩ := gate.first m.splice old p v lv met
    have eqn : s.path v = s.path d.c ++ z :: b := (m.splice.meet v lv met).trans
      (congrArg (s.path d.c ++ ·) hs)
    have route := a _ lv
    rw [eqn] at route
    have nd := p.simple _ lv
    rw [eqn] at nd
    have stop : ∀ u ∈ b, ∀ w, ¬d.Cause s.A u w := by
      intro u hu w cause
      have ou := valid.old_of_adj cause.2.2.1
      have pr := loc.ord.child m.branch ou cause.1 cause.2.2.1
      have pen : Pending s u :=
        ⟨(m.branch.ancestor u ou cause.1).1,Bool.eq_false_iff.mpr pr.2.2⟩
      have mem : u ∈ s.path v := by rw [eqn]; simp [hu]
      obtain ⟨q,ee⟩ := ent.path v lv u pen mem
      have par : s.parent u = d.c := pr.1
      rw [par] at ee
      have ez := (List.cons.inj (List.append_cancel_left (eqn.symm.trans ee))).1
      exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (ez.symm ▸ hu)
    obtain ⟨e,tail⟩ := route.split (a _ lc)
    have edge : Adj (d.after s.A) d.tip z :=
      (valid.tip (valid.old_of_adj e.symm)).mpr ⟨inside,e⟩
    have rem : OpenRoute (d.after s.A) b v := by
      apply tail.mono
      intro i hi j hj e
      by_contra absent
      exact (Step2.removed e absent valid).elim (stop i hi j) (stop j hj i)
    obtain ⟨q,hq,rt⟩ := rem
    rw [hs,Path.splice,hq,← List.cons_append,← List.append_assoc]
    exact ⟨_,rfl,by simpa only [List.append_assoc,List.singleton_append] using (tip.finish edge).append rt⟩
  · next bad => exact (a v lv).away (Bool.eq_false_iff.mpr bad) valid

end UMP.HI.Config
