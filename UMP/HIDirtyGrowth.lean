import UMP.HIDryContact

/-! # Strict ascent of exits even after redirection to nested tips -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

def Ascent (c : Config V) (s : State V F) :=
  ∀ z, s.known z = true → s.labeled z = true → ¬s.Sealed z →
    c.height s (s.parent z) < c.height s z

omit [DecidableEq F] in
theorem Ascent.pivot {d : Step2 V} (a : c.Ascent s)
    (data : c.PivotData s t k d) (bound : c.ParentStage t k)
    (late : c.Later s t k d.tip)
    (prior : ∀ z, s.labeled z = true → t.known z = true →
      s.known z = true ∧ c.height t (t.parent z) = c.height s (s.parent z)) :
    c.Ascent t := by
  intro z hz l active
  cases old : s.labeled z with
  | true =>
    obtain ⟨known,par⟩ := prior z old hz
    rw [par,data.extension.prior old]
    apply a z known old
    intro quiet
    apply active
    intro y e
    rw [data.matrix] at e
    have fixed := data.valid.unchanged (data.extension.fresh _ old)
      (fun x hx => data.register.whole _ _ (quiet _ hx)) (y := y)
    exact Classical.byContradiction fun ne => data.register.apart ne (quiet y (fixed.mp e))
  | false =>
    apply (bound _ hz).trans_lt
    apply late z l old
    rintro rfl
    apply active
    intro w e
    rw [data.matrix] at e
    have hw : d.inside w = true :=
      Bool.eq_true_of_not_eq_false fun no => data.valid.no_tip no e
    exact (data.register.rewrite data.valid.t).trans (data.register.rewrite hw).symm


theorem Ascent.plain (a : c.Ascent s) (loc : c.Local s) (p : c.Virgin s y)
    (lab : s.labeled u = true) (ry : c.real y = true) (rm : c.real (c.mate y) = true) :
    c.Ascent (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have stable (z) (l : s.labeled z = true) : c.height t z = c.height s z := by
    simp [t,discover,height,lower,prepare,(p.away (.inl l)).2]
  intro z hz l active
  cases old : s.labeled z with
  | false =>
    have eq : z = c.mate y := by simpa [discover,lower,prepare,old] using l
    subst z
    change c.height t (t.parent (c.mate y)) < Path.level c.real (t.path _)
    rw [show t.parent (c.mate y) = u by simp [t,discover,lower,prepare,pair],stable _ lab,
      show t.path (c.mate y) = s.path u ++ [y,c.mate y] by simp [t,discover,lower],
      ((loc.mass _ lab).lower ry rm).level]
    exact Nat.lt_succ_self _
  | true =>
    obtain ⟨ny,nm⟩ := p.away (.inl old)
    have known : s.known z = true := by simpa [discover,lower,prepare,pair,ny,nm] using hz
    change c.height t (t.parent z) < c.height t z
    rw [show t.parent z = s.parent z by simp [t,discover,lower,prepare,pair,ny,nm],
      stable (s.parent z) (loc.ord.pred _ known),stable _ old]
    apply a z known old
    intro quiet
    apply active
    intro w e
    have same := quiet w e
    simp [discover,lower,prepare,loc.pair_whole p _ _ same,same]

end UMP.HI.Config
