import UMP.UnitStepCode

/-! # Simulation of each loop body, with the control charges left over -/
namespace UMP.UnitCost.Phased
open UnitFirst UnitIteration
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q k) (hq : 2 ≤ q)

def mask (s : Selection n) := Array.ofFn fun i : Fin n => decide (i ∈ s)

theorem masked (s : Selection n) :
    (mask s).size = n ∧ selected n (mask s) = s := by
  refine ⟨by simp [mask],?_⟩
  ext i
  simp [selected,mask]

theorem firstAt_spec (hn : 0 < n) (T : Stored.Packed F s Z) (i : ℕ) :
    let u := firstAt R hq r n i (encode s Z T)
    let a := UnitLater.turn R hq T (i+2)
    u.1 = stored a.1 ∧ u.2 + 2 ≤ 2*a.2 := by
  obtain ⟨eq,le⟩ := UnitIteration.run_spec R hq hn T false (i+2)
  simp only [phase,Bool.false_eq_true,ite_false] at eq le
  dsimp only [firstAt]
  rw [eq]
  exact ⟨rfl,by omega⟩

theorem lastAt_spec (hn : 0 < n) (T : Stored.Packed F s Z) (i : ℕ) :
    let u := lastAt R hq r n i (encode s Z T)
    let z := single R hq T
    u.1 = (stored z.1,z.2.1) ∧ u.2 + 3 ≤ 2*z.2.2 := by
  obtain ⟨eq,le⟩ := UnitIteration.run_spec R hq hn T true 0
  simp only [phase,ite_true] at eq le
  exact ⟨eq,by dsimp only [lastAt]; omega⟩

theorem finish_next (x : Encoded F) (i f : ℕ) :
    finish R hq r n i (f+1) x =
      let a := lastAt R hq r n i x
      if a.1.2 then (a.1.1,a.2+2)
      else
        let z := finish R hq r n (i+1) f a.1.1
        (z.1,a.2+3+z.2) := by
  simp only [finish,List.range'_succ,stopping]

theorem sweep_next (x : Encoded F) (i f : ℕ) :
    sweep R hq r n i (f+1) x =
      let a := firstAt R hq r n i x
      let z := sweep R hq r n (i+1) f a.1
      (z.1,a.2+2+z.2) := by
  simp only [sweep,List.range'_succ,iterate]

end UMP.UnitCost.Phased
