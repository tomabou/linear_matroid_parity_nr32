import UMP.HILocationSteps

/-!
# Upper endpoints across a block boundary

For any known vertex separated from its parent, an edge to the
parent forces the vertex to be upper. A separated upper endpoint
is pending. Both statements include vertices absent from VL.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] {s : State V F} {c : Config V}
  {k i : ℕ} {y u : V}

structure Boundary (s : State V F) : Prop where
  so2 : ∀ z, s.known z = true → s.block z ≠ s.block (s.parent z) →
    Adj s.A z (s.parent z) → s.upper z = z
  entry : ∀ z, s.known z = true → s.upper z = z →
    s.block z ≠ s.block (s.parent z) → s.labeled z ≠ true

variable [DecidableEq V] [Fintype V] [DecidableEq F]

theorem Core.boundary (a : c.Core s) : Boundary s :=
  ⟨fun z hz ne => a.ord.so2 z hz (bne_iff_ne.mpr ne),
    fun z hz h ne => a.ord.entry z hz h (bne_iff_ne.mpr ne)⟩

theorem Core.plain_boundary (a : c.Core s) (sp : c.Space s)
    (p : c.Virgin s y) (ne : c.mate y ≠ y)
    (miss : c.model.edge s u (c.mate y) = false) : Boundary (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have read := a.grow_read (k := k) (u := u) sp p false
  have old (z : V) (hz : t.known z = true) (out : c.pair y z ≠ true) :
      s.known z = true ∧ t.parent z = s.parent z ∧ t.upper z = s.upper z ∧
        t.labeled z = s.labeled z := by
    have m : z ≠ c.mate y := fun h => out (pair_names.mpr (.inr h))
    simpa [t,discover,lower,prepare,out,m] using hz
  change Boundary t
  constructor
  · intro z hz sep adj
    by_cases b : c.pair y z = true
    · have par : t.parent z = u := by simp [t,discover,lower,prepare,b]
      rw [par] at adj
      rcases pair_names.mp b with e|e
      · subst z
        simp [t,discover,lower,prepare,b]
      · subst z
        have h : c.model.edge s u (c.mate y) = true := edge_iff.mpr adj.symm
        exact Bool.noConfusion (miss.symm.trans h)
    · obtain ⟨l,par,up,_⟩ := old z hz b
      rw [par] at adj sep
      rw [up]
      exact a.boundary.so2 z l (fun e => sep (read_preserves read _ _ e)) adj
  · intro z hz up sep lab
    by_cases b : c.pair y z = true
    · have e : y = z := by simpa [t,discover,lower,prepare,b] using up
      subst z
      simp [t,discover,lower,prepare,(p.fresh _ (.inl rfl)).2,ne.symm] at lab
    · obtain ⟨l,par,eq,prev⟩ := old z hz b
      rw [par] at sep
      exact a.boundary.entry z l (eq.symm.trans up) (fun e => sep (read_preserves read _ _ e))
        (prev.symm.trans lab)

theorem Local.instant_boundary (a : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) (both : c.model.edge s u (c.mate y) = true) :
    Boundary (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data := immediate_data (k := k) (d := d) a sp p rfl lab
    (edge_iff.mp edge) (edge_iff.mp both)
  have v := data.valid
  have read := a.grow_read (k := k) (u := u) sp p true
  have oy : d.old y := v.old_of_adj (edge_iff.mp edge).symm
  have om : d.old (c.mate y) := v.old_of_adj (edge_iff.mp both).symm
  have step := p.immediate (k := k) data.extension.toSplice
    (fun _ h => sp.old (.inr h)) (by rintro z (rfl|rfl); exact oy; exact om)
    (fun _ h => by rw [make_old h]; exact pair_iff) v.t
  change Boundary t
  constructor
  · intro z hz ne adj
    exact step.so2 v a.ord read.apart hz (bne_iff_ne.mpr ne) adj
  · intro z hz up sep l
    by_cases inside : d.inside z = true
    · have nb : z ≠ d.bud := fun e =>
        Bool.noConfusion (data.register.bud.2.symm.trans (e ▸ l))
      have nt : z ≠ d.tip := by
        intro e
        subst z
        have eq : d.bud = d.tip := by
          change (if d.tip = d.bud ∨ d.tip = d.tip then d.bud else _) = d.tip at up
          simpa using up
        exact v.preserved.flip v.bud_tip (congrArg c.base eq)
      have pair : c.pair y z = true := (make_old (show d.old z from ⟨nb,nt⟩)).symm.trans inside
      have par : t.parent z = d.tip := by
        change (c.prepare s u y).redirect d z = _
        simp [State.redirect,nb,nt,inside,prepare,pair,show d.c = u from rfl]
      rw [par] at sep
      exact sep ((data.register.rewrite inside).trans (data.register.rewrite v.t).symm)
    · have out := Bool.eq_false_iff.mpr inside
      have o : d.old z := v.outside out
      have off : c.pair y z = false := (make_old o).symm.trans out
      have known : s.known z = true := by
        change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true at hz
        simpa [off,o.1,o.2] using hz
      have par : t.parent z = s.parent z := by
        change (c.prepare s u y).redirect d z = _
        simp [State.redirect,o.1,o.2,out,prepare,off]
      rw [par] at sep
      have upper : s.upper z = z := by
        change (if z = d.bud ∨ z = d.tip then d.bud else (c.prepare s u y).upper z) = z at up
        simpa [o.1,o.2,prepare,off] using up
      obtain ⟨h1,h2⟩ := p.away (.inr known)
      change (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = true at l
      exact a.toCore.boundary.entry z known upper (fun e => sep (read_preserves read _ _ e))
        (by simpa [o.2,h1,h2] using l)

end UMP.HI.Config
