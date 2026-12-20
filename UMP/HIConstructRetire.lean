import UMP.HIConstructStart

/-!
# Every retired vertex is labeled

Even in the immediate branch both line endpoints get labels. In
ordinary insertion, g is the first member of the high arm, hence is
either labeled already or included in the actual Step 4 batch. This
argument uses no postcondition of the tree update.
-/

namespace UMP.HI
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V]
  {s : State V F} {c : Config V} {f : Fork V} {k : ℕ} {g x y : V}

def State.Quiet (s : State V F) := ∀ z, s.retired z = true → s.labeled z = true

namespace Config

omit [Fintype V] [Field F] in
theorem quiet_start (c : Config V) (A : V → V → F) : (c.start A).Quiet := by
  intro z hz
  simp [start] at hz

theorem quiet_discover (old : s.Quiet) (flag : Bool) :
    (c.discover s k x y flag).Quiet := by
  intro z hz
  cases flag
  · have l := old z hz
    simp [discover,lower,prepare,l]
  · change (s.retired z || z == y) = true at hz
    rcases Bool.or_eq_true_iff.mp hz with oldz|newz
    · simp [discover,instant,State.join,lower,State.pivot,prepare,old _ oldz]
    · simp [discover,instant,State.join,lower,newz]

theorem quiet_insert (old : s.Quiet) (inArm : g ∈ f.high) :
    (c.insertArm s k x y f (c.step s f g)).Quiet := by
  intro z hz
  let w := s.pivot (c.step s f g)
  change (w.labeled z || (w.batch c f).contains z) = true
  by_cases l : w.labeled z = true
  · simp [l]
  apply Bool.or_eq_true_iff.mpr
  right
  rw [List.contains_iff_mem,State.batch_mem]
  refine ⟨?_,Bool.eq_false_iff.mpr l⟩
  change (s.retired z || z == g) = true at hz
  rcases Bool.or_eq_true_iff.mp hz with h|h
  · exact (l (by simp [w,State.pivot,old _ h])).elim
  · rw [beq_iff_eq.mp h]
    exact List.mem_append_left _ inArm

theorem quiet_merge (old : s.Quiet) : (c.merge s k x y).Quiet := by
  unfold merge
  split
  · exact old
  · next f found =>
    split
    · split
      · exact old
      · next g first =>
        exact quiet_insert old (List.mem_of_mem_head? first)
    · intro z hz
      have l := old z hz
      simp [reuse,State.join,State.install,l]

variable [DecidableEq F] {P : State V F → Prop} {A : V → V → F}

theorem Invariant.retired (a : c.Invariant P) (ok : P (c.start A)) (k : ℕ) :
    (c.model.rounds k (c.start A)).state.Quiet := by
  have strong : c.model.Law (fun z => P z ∧ z.Quiet) := by
    apply a.paths.updates.law.strengthen
    intro s l t step old
    cases step with
    | grow => exact quiet_discover old _
    | blossom => exact quiet_merge old
  have core := a.core _ ok
  have read := core.readout (t := c.start A) (fun _ h => h) (fun _ _ h => h)
  have fit := (Model.Bins.of_table read.read core.good a.paths.width read.input).fits
    core.bi read.old
  have h := strong.rounds_spec ⟨ok,quiet_start _ _⟩ fit k
  cases e : c.model.rounds k (c.start A) with
  | done t =>
    rw [e] at h
    exact h.good.2
  | hit t l x y =>
    rw [e] at h
    exact h.1.2

end Config
end UMP.HI
