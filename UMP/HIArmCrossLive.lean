import UMP.HIArmCross

/-!
# A retired label cannot cross to a different block

For the real updates, every vertex read from VL is live. In particular,
inserting a bud in a blossom cannot retire an old slot. Indeed its high
successor would then be an already labeled child of the insertion point,
contradicting the parent-order invariant. The immediate case uses freshness
of both members of the discovered line.
-/

namespace UMP.HI
variable {V F : Type} {s t : State V F} {u x y v g : V} {c : Config V} {k : ℕ}
    {f : Fork V} {d : Step2 V}

def State.LiveSlots (s : State V F) := ∀ x, s.Listed x → s.retired x = false

theorem State.LiveSlots.sealed [Field F] (a : s.LiveSlots) (active : s.Available) (lx : s.labeled x = true)
    (ret : s.retired x = true) : s.Sealed x :=
  (active x lx).resolve_left fun l => Bool.noConfusion ((a x l).symm.trans ret)

variable [DecidableEq V]

theorem State.LiveSlots.install (a : s.LiveSlots) {xs : List V} {paths : V → List V}
    {ret : Option (V × V)} : (s.install c xs paths ret).LiveSlots := by
  rintro z ⟨p,hz⟩
  rcases VL.mem_push.mp hz with old|⟨mem,_⟩
  · exact a z ⟨p,old⟩
  · change s.retired z = false
    simpa using (List.mem_filter.mp mem).2

theorem State.LiveSlots.lower (a : s.LiveSlots) {p : List V} {fresh : Option V}
    (z : s.retired (c.mate y) = false) : (c.lower s p y fresh).LiveSlots := by
  rintro w ⟨q,hw⟩
  rcases VL.mem_push.mp hw with old|⟨mem,_⟩
  · exact a w ⟨q,old⟩
  · rw [List.mem_singleton.mp mem]
    exact z

variable [Field F]

theorem State.LiveSlots.pivot (a : s.LiveSlots) (miss : ¬s.Listed d.g) :
    (s.pivot d).LiveSlots := by
  intro z listed
  have ne : z ≠ d.g := fun h => miss (h ▸ (show s.Listed z from listed))
  change (s.retired z || z == d.g) = false
  simp [a _ listed,ne]

variable [Fintype V] [DecidableEq F]

theorem Config.Core.labels (core : c.Core s) (l : s.Listed x) : s.labeled x = true := by
  obtain ⟨p,m⟩ := l
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
  exact (core.ord.slots _ _ _ h).1

theorem State.LiveSlots.discover (a : s.LiveSlots) (core : c.Core s) (quiet : s.Quiet)
    (line : c.Virgin s y) (ne : c.mate y ≠ y) (flag : Bool) :
    (c.discover s k u y flag).LiveSlots := by
  have mate : s.retired (c.mate y) = false := Bool.eq_false_iff.mpr fun h =>
    (line.away (.inl (quiet _ h))).2 rfl
  have prep : (c.prepare s u y).LiveSlots := a
  cases flag with
  | false => exact prep.lower mate
  | true =>
    let d := c.make s u y (c.pair y)
    have miss : ¬(c.prepare s u y).Listed d.g := fun l => (line.away (.inl (core.labels l))).1 rfl
    have active : ((c.prepare s u y).pivot d).retired (c.mate y) = false := by
      change (s.retired (c.mate y) || c.mate y == y) = false
      simp [mate,ne]
    exact (prep.pivot miss).lower active

theorem State.LiveSlots.insert (a : s.LiveSlots) (core : c.Core s) (m : c.NewArm s f g) :
    (c.insertArm s k x y f (c.step s f g)).LiveSlots := by
  have mem := List.mem_of_mem_head? (show g ∈ f.high.head? from m.first)
  have miss : ¬s.Listed (c.step s f g).g := by
    intro l
    have lab := core.labels l
    exact (core.ord.child m.branch (m.splice.fresh _ lab)
      (m.inside (f.contains s (List.mem_append_left _ mem))) m.arc.symm).2.2 lab
  exact (a.pivot miss).install (ret := some (g,(c.step s f g).bud))

theorem State.LiveSlots.trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    {A : V → V → F} {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s) :
    s.LiveSlots ∧ s.Quiet := by
  induction tr with
  | refl => exact ⟨fun _ _ => rfl,Config.quiet_start _ _⟩
  | next tr step ih =>
    have pre := bank.beforeChart (F := F)
    have good := step.ready.good
    have loc := pre.table _ ⟨good,good.2.2.1.tracked.table⟩
    cases step with
    | grow _ _ _ _ inp un _ =>
      exact ⟨ih.1.discover loc.toCore ih.2 (loc.virgin inp un).1
        (ne _ (List.mem_of_getElem? inp)) _,Config.quiet_discover ih.2 _⟩
    | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
      obtain ⟨f,found,_,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
      refine ⟨?_,Config.quiet_merge ih.2⟩
      change (c.merge _ _ x y).LiveSlots
      by_cases eq : f.left = f.right
      · obtain ⟨g,m⟩ := branch eq
        rw [m.merge found]
        exact ih.1.insert loc.toCore m
      · rw [Config.reuse_eq eq found]
        exact ih.1.install (ret := none)

end UMP.HI
