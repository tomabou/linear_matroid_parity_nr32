import UMP.UnitStepLoops
import UMP.UnitLaterUniform

/-! # Optimality and cost of the composed loops on an encoded input -/
namespace UMP.UnitCost.Phased
open UnitFirst UnitIteration
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q k) (hq : 2 ≤ q)

open Augment Dictionary HI Root.UnitStep.Stack
variable {C δ : ℝ} {m : ℕ} {A : PairMatrix F r n} {T : Stored.Packed F s Z}

theorem optimal (rate : Rate R hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : UnitSearch.FitsSize n r m) (rd : Layers.Ready A 2 s) :
    let p := exe R hq r n (longLayer r - 2,encode s Z T)
    p.1.size = n ∧ Optimal A (selected n p.1) ∧
      (p.2:ℝ) ≤ 2*UnitLater.total C δ m n r + 20 := by
  have last : 2 + (longLayer r - 2) = longLayer r := by unfold longLayer; omega
  have hn : 0 < n := by have := UnitSearch.dim ad; have := ad.1; omega
  obtain ⟨opt,cost⟩ := UnitLater.optimal R hq rate pos hd ad h good cap rd le_rfl last
  obtain ⟨eq,le⟩ := exe_spec R hq hn T (longLayer r - 2)
  obtain ⟨size,pick⟩ := masked (UnitLater.loop R hq (longLayer r - 2) 2 T).1
  dsimp only
  rw [eq,pick]
  refine ⟨size,opt,(Nat.cast_le (α:=ℝ) |>.mpr le).trans ?_⟩
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left cost (by norm_num)) le_rfl

end UMP.UnitCost.Phased
