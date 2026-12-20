import UMP.UnitStepBody

/-! # The composed scalar loops refine the metered recurrence -/
namespace UMP.UnitCost.Phased
open UnitFirst UnitIteration
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q k) (hq : 2 ≤ q)

theorem finish_spec (hn : 0 < n) (T : Stored.Packed F s Z) (i f : ℕ) :
    let b := finish R hq r n i f (encode s Z T)
    let z := UnitSearch.suffix R hq f T
    b.1.1 = mask z.1 ∧ b.2 ≤ 2*z.2 := by
  induction f generalizing i s Z with
  | zero => exact ⟨rfl,by simp only [finish,List.range'_zero,stopping,UnitSearch.suffix]; decide⟩
  | succ f ih =>
    obtain ⟨step,cost⟩ := lastAt_spec R hq hn T i
    rw [finish_next,UnitIteration.single_next]
    dsimp only [after]
    rw [step]
    let t := (single R hq T).1
    by_cases done : (single R hq T).2.1 = true
    · simp only [done,ite_true]
      exact ⟨rfl,by omega⟩
    · obtain ⟨mask',tail⟩ := ih t.table (i+1)
      simp only [done,Bool.false_eq_true,ite_false,stored]
      exact ⟨mask',by dsimp only [t] at tail; omega⟩

theorem execute_spec (hn : 0 < n) (T : Stored.Packed F s Z) (i f : ℕ) :
    let a := sweep R hq r n i f (encode s Z T)
    let b := finish R hq r n 0 (r/2+1) a.1
    let z := UnitLater.loop R hq f (i+2) T
    b.1.1 = mask z.1 ∧ a.2+b.2 ≤ 2*z.2 + 1 := by
  induction f generalizing i s Z with
  | zero =>
    obtain ⟨out,le⟩ := finish_spec R hq hn T 0 (r/2+1)
    simp only [sweep,List.range'_zero,iterate,UnitLater.loop]
    exact ⟨out,by omega⟩
  | succ f ih =>
    obtain ⟨step,cost⟩ := firstAt_spec R hq hn T i
    rw [sweep_next,UnitLater.loop]
    dsimp only
    rw [step]
    obtain ⟨out,tail⟩ := ih (UnitLater.turn R hq T (i+2)).1.table (i+1)
    unfold stored
    rw [show i+1+2 = i+2+1 by omega] at tail
    exact ⟨out,by omega⟩

theorem exe_spec (hn : 0 < n) (T : Stored.Packed F s Z) (f : ℕ) :
    let x := exe R hq r n (f,encode s Z T)
    let z := UnitLater.loop R hq f 2 T
    x.1 = mask z.1 ∧ x.2 ≤ 2*z.2 + 20 := by
  obtain ⟨eq,le⟩ := execute_spec R hq hn T 0 f
  dsimp only [exe]
  rw [Nat.zero_add] at le
  exact ⟨eq,by omega⟩

end UMP.UnitCost.Phased
