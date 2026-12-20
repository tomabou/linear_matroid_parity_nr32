import UMP.UnitSplitCode

/-! # Correctness and charge of the finite-alphabet input wrapper -/
namespace UMP.UnitCost.Complete
open Augment Dictionary Dictionary.Three Root.UnitStep.Stack UnitAlphabet
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r q d m : ℕ} {A : PairMatrix F r n}
    {R : Rect.Seed F q d} {hq : 2 ≤ q} {ε C K : ℝ}

theorem linear_pay {c w : ℕ} (he : 0 < ε) (hr : 0 < r) (le : w ≤ c*(2*n)*r) :
    (w:ℝ) ≤ (c:ℝ) * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  have base : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le base (by linarith))
    (by positivity)

theorem distinct_spec (L : Letters F m) (p : Program F)
    (he : 0 < ε) (pos : 0 < K) (ad : Admissible A)
    (good : Solves p (Split.compression A L).reduced K ε) :
    Solves (Split.wrap L p) A (K + Split.extra m) ε := by
  let c := Split.compression A L
  let y := p.run c.reduced ()
  let u := Split.index A L
  let t := Split.spread.run A (u.2.2,y.1)
  have h := c.lift_optimal good.2.1
  have cost : (y.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
    apply good.2.2.trans
    have := c.count_le
    gcongr
  have paid := linear_pay (n := n) he ad.1 (Split.overhead A L ad y.1)
  have same : selected n t.1 = c.lift (selected u.1 y.1) :=
    Split.lifted (Split.directory_spec A L).2.1 (Split.directory_spec A L).1 y.1 good.1
  unfold Solves
  rw [Split.wrap_run]
  refine ⟨(Split.spread_spec A _ _).1,same.symm ▸ h,?_⟩
  rw [add_mul,add_mul]
  apply le_trans _ (add_le_add cost paid)
  change (↑(((Split.directory L).run A ()).2 + copyFee u.1 r + y.2 + t.2 + 26):ℝ) ≤
    ↑y.2 + ↑(((Split.directory L).run A ()).2 + copyFee u.1 r + t.2 + 26)
  push_cast
  exact le_of_eq (by ring)

end UMP.UnitCost.Complete
