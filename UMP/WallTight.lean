import UMP.WallTightNumeric

/-! # Complementarity of the actual expanded test

Later entrances meet only preceding exits. A first entrance that
inherits the tip meets only the start. All remaining contacts are
covered by the tight numerical and masked test calculations.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Sum

set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {u v : V (Fin xs.length) Bool}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem forced_levels (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (pair : forced (owner xs) (Plan.step xs) u v = true) (k : ℕ) :
    recoveryGrade s Z t j H k xs u + recoveryGrade s Z t j H k xs v = 2*t.tick H+1 := by
  rcases u with i|i|b <;> rcases v with l|l|a <;> try contradiction
  have c := scheduleLog_contacts h good bound hit
  have mi := onTable _ (xs.get_mem i)
  have ml := onTable _ (xs.get_mem l)
  obtain ⟨same,nextStep⟩ := of_decide_eq_true pair
  change (xs.get l).owner = (xs.get i).owner at same
  change (xs.get l).index - 1 + 1 = (xs.get i).index - 1 at nextStep
  have pos := table_pos c mh ml
  have sum := (table_bounded h good bound hit mh valid mi).2.2.2.2
  change (xs.get i).enter.grade + (xs.get l).exit.grade = _
  cases eq : (xs.get i).owner with
  | inl e =>
    have one : (xs.get i).index = 1 := congrArg Pair.index (table_atom c mh mi eq).2.symm
    omega
  | inr C =>
    have hi : (xs.get i).exit.grade = beginAt s Z t j C + (xs.get i).index :=
      congrArg (fun a => a.exit.grade) (table_child c mh mi eq).2.2.symm
    have hl : (xs.get l).exit.grade = beginAt s Z t j C + (xs.get l).index :=
      congrArg (fun a => a.exit.grade) (table_child c mh ml (same.trans eq)).2.2.symm
    omega

theorem pinned_levels (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (early : later (Plan.step xs) u = false)
    (pinned : pin s Z t j H xs (project (owner xs) u) = true)
    (start : project (owner xs) v = inr (inr false)) (k : ℕ) :
    recoveryGrade s Z t j H k xs u + recoveryGrade s Z t j H k xs v = 2*t.tick H+1 := by
  rcases u with i|i|b <;> try contradiction
  have c := scheduleLog_contacts h good bound hit
  have mi := onTable _ (xs.get_mem i)
  have zero : (xs.get i).index - 1 = 0 := by_contra fun no =>
      Bool.false_ne_true (early.symm.trans (decide_eq_true no))
  have pos := table_pos c mh mi
  have one : (xs.get i).index = 1 := by omega
  have sum := (table_bounded h good bound hit mh valid mi).2.2.2.2
  have ag : recoveryGrade s Z t j H k xs v = beginAt s Z t j H := by
    rcases v with (l|l|(_|_)) <;> first | rfl | simp [Shell.Chain.project] at start
  rw [ag]
  change (xs.get i).enter.grade + _ = _
  change pin s Z t j H xs (inl (xs.get i).owner) = true at pinned
  cases eq : (xs.get i).owner with
  | inl e => rw [eq] at pinned; contradiction
  | inr C =>
    rw [eq] at pinned
    have inheritedTip : lookupTip s Z t j H ∈ C := of_decide_eq_true pinned
    obtain ⟨mc,_,record⟩ := table_child c mh mi eq
    have tip := (inherited c mh ((c.src.wallKids_child mh).mp mc) inheritedTip).2.2.1
    have grade : (xs.get i).exit.grade = beginAt s Z t j C + (xs.get i).index :=
      congrArg (fun a => a.exit.grade) record.symm
    omega

/-- Works also for singular tests, repeated slots and nonprefix lists.
The test height need not be bounded in advance. -/
theorem expandedTest_complementary (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (k : ℕ) (β : Test n r N F) :
    Complementary (2*t.tick H+1) (recoveryGrade s Z t j H k xs)
      (expandedTest s Z t j H (ds.map Step2.pivot) xs k β) := by
  intro u v nz
  rw [expandedTest,physical,expanded,Matrix.of_apply] at nz
  split at nz
  · split at nz
    next f => exact forced_levels h good bound hit mh valid onTable f k
    next => contradiction
  next left =>
    split at nz
    · split at nz
      next f => exact (Nat.add_comm _ _).trans (forced_levels h good bound hit mh valid onTable f k)
      next => contradiction
    next right =>
      have lu := Bool.eq_false_iff.mpr left
      have lv := Bool.eq_false_iff.mpr right
      rw [installPin,Matrix.of_apply] at nz
      split at nz
      next pu =>
        split at nz
        next anchor => exact pinned_levels h good bound hit mh valid onTable lu pu anchor k
        next => contradiction
      next =>
        split at nz
        next pv =>
          split at nz
          next anchor =>
            exact (Nat.add_comm _ _).trans
              (pinned_levels h good bound hit mh valid onTable lv pv anchor k)
          next => contradiction
        next => exact numeric_levels h good bound hit mh valid onTable lu lv nz

end UMP.HI.PhaseLink.Reduced.Static.Join
