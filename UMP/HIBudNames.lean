import UMP.HILocalSteps
import UMP.HIConstructGeometry

/-!
# Recovering the bud at a shared block

Every vertex without a label names its own block. A block with two
distinct labeled vertices has a pending bud, and the block name is
exactly that bud. Ordinary Grow creates at most one label in its new
block. All other registrations redirect the whole block to the bud.
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {c : Config V} {x y u : V}
  {b : V} {mask : V → Bool} {k : ℕ} {f : Fork V}

structure BudNames (s : State V F) : Prop where
  waiting : ∀ z, s.labeled z = false → s.block z = z
  two : ∀ x y, s.labeled x = true → s.labeled y = true → x ≠ y →
    s.block x = s.block y → s.block x = s.bud x ∧ Pending s (s.bud x)

variable [DecidableEq V]

theorem BudNames.start (c : Config V) (A : V → V → F) : BudNames (c.start A) :=
  ⟨fun _ _ => rfl,fun _ _ _ _ ne eq => (ne eq).elim⟩

variable [Field F] [Fintype V]

theorem BudNames.plain (a : BudNames s) (p : c.FreshLine s y) :
    BudNames (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have old : ∀ z, t.labeled z = true → c.pair y z = true → z = c.mate y := by
    intro z hz inside
    simpa [t,discover,lower,prepare,(p.unmarked z inside).2] using hz
  have same : ∀ z, t.block z = y ↔ c.pair y z = true := by
    intro z
    by_cases hz : c.pair y z = true
    · simp [t,discover,lower,prepare,hz]
    · have ne : s.block z ≠ y := fun e =>
        hz (pair_names.mpr (.inl ((p.singleton _ (pair_names.mpr (.inl rfl)) _).mp e)))
      simp [t,discover,lower,prepare,hz,ne]
  constructor
  · intro z hz
    simp [discover,lower,prepare] at hz
    simp [discover,lower,prepare,pair,hz.2,a.waiting _ hz.1]
    tauto
  · intro x z hx hz ne eq
    change t.block x = t.block z at eq
    have out : t.block x ≠ y := by
      intro e
      exact ne ((old x hx ((same _).mp e)).trans
        (old z hz ((same _).mp (eq.symm.trans e))).symm)
    have ox := mt (same x).mpr out
    have oz := mt (same z).mpr (show t.block z ≠ y from fun e => out (eq.trans e))
    have de : x ≠ c.mate y := fun e => ox (pair_names.mpr (.inr e))
    have dz : z ≠ c.mate y := fun e => oz (pair_names.mpr (.inr e))
    simp [t,discover,lower,prepare,ox,oz,de,dz] at hx hz eq
    obtain ⟨name,pend⟩ := a.two _ _ hx hz ne eq
    have miss : s.bud x ≠ c.mate y := fun e =>
      Bool.noConfusion (pend.1.symm.trans (p.unmarked _ (pair_names.mpr (.inr e))).1)
    simp [discover,lower,prepare,ox,name,Pending,pend.1,pend.2,miss]

variable [DecidableEq F]

theorem BudNames.register (a : BudNames s) (core : c.Core s)
    (r : s.Register t k mask b)
    (names : ∀ z, t.bud z = if mask z then b else s.bud z) : BudNames t := by
  constructor
  · intro z hz
    cases e : mask z with
    | false =>
      have un : s.labeled z = false := Bool.eq_false_iff.mpr (fun l =>
        Bool.noConfusion (hz.symm.trans (r.keep _ l)))
      exact (r.stay e).trans (a.waiting z un)
    | true =>
      have eq : z = b := by
        by_contra ne
        exact Bool.noConfusion (hz.symm.trans (r.assign _ e ne))
      exact (r.rewrite e).trans eq.symm
  · intro x y hx hy ne eq
    cases e : mask x with
    | true => rw [names,ite_eq_left e,r.rewrite e]; exact ⟨rfl,r.bud⟩
    | false =>
      have ey : mask y = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact Bool.noConfusion (e.symm.trans
          (r.repr _ ((r.stay e).symm.trans (eq.trans (r.rewrite h)))))
      have prev := (r.stay e).symm.trans (eq.trans (r.stay ey))
      have prior : ∀ z w, mask z = false → t.labeled z = true → z ≠ w →
          s.block z = s.block w → s.labeled z = true := by
        intro z w out lab diff same
        cases known : s.known z with
        | false => exact (diff (core.single _ known w same.symm).symm).elim
        | true =>
          apply Bool.eq_true_of_not_eq_false
          intro un
          exact Bool.noConfusion (lab.symm.trans (r.outside _ out ⟨known,un⟩).2)
      obtain ⟨name,wait⟩ := a.two _ _ (prior _ _ e hx ne prev)
        (prior _ _ ey hy ne.symm prev.symm) ne prev
      have outside := (r.whole _ _ (a.waiting _ wait.2 |>.trans name.symm)).trans e
      rw [names,ite_eq_right (by simp [e]),r.stay e]
      exact ⟨name,r.outside _ outside wait⟩

end UMP.HI.Config
