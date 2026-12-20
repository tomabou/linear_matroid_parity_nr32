import UMP.UnitRestore

/-! # Restoration budgets for an opening or a single augmentation

A general dictionary exchange is bounded by the actual number of
panels. After an augmentation, one can alternatively use the sharper
distance-dependent bound to sum charges over a suffix. -/
namespace UMP.UnitRestore
open Dictionary Root.UnitStep.Stack Augment HI.Carry Real
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ}
    {A : PairMatrix F r n} {s t : Selection n} {Z W : Finset (Fin r)} {B δ : ℝ}
    (R : Rect.Seed F q k) (hq : 2 ≤ q)

omit [DecidableEq F] in
theorem batches_le (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) (hr : 0 < r) :
    batches s t Z W ≤ 2*r.sqrt := by
  have len : (Panels.Exec.rows s t Z W).length ≤ r := by
    apply le_trans (Panels.Exec.rows_nodup s t Z W).length_le_card
    simpa [Index,Nat.mul_comm] using h.2.le
  have sq := Nat.lt_succ_sqrt' r
  have pos : 0 < r.sqrt := by
    by_contra! z
    have := Nat.eq_zero_of_le_zero z
    simp [this] at sq
    omega
  unfold batches
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith

theorem exchange_long_le (T : Stored.Packed F s Z) (rate : Rate R hq B δ)
    (pos : 0 < B) (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W) :
    ((exchange R hq t W T).2:ℝ) ≤ 12 * longCost n r B δ := by
  have hs : (batches s t Z W:ℝ) ≤ 2*√(r:ℝ) := by
    have d := (Nat.cast_le (α := ℝ)).mpr (batches_le h t W ad.1)
    rw [Nat.cast_mul,Nat.cast_ofNat] at d
    exact d.trans (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
  have one : (1:ℝ) ≤ √r := Real.one_le_sqrt.mpr (by exact_mod_cast ad.1)
  have lg := le_mul_of_one_le_right (show 0 ≤ 2*√(r:ℝ) by positivity) (Cost.logFactor_ge_one ad.1)
  have A : (batches s t Z W:ℝ) + 1 ≤ 2*(2*√(r:ℝ)*Cost.logFactor r) := by
    linarith only [hs,one,lg]
  exact (exchange_le R hq rate pos ad h g T).trans
    ((mul_le_mul_of_nonneg_left A (show 0 ≤ 6*perPanel n r B δ by unfold perPanel; positivity)).trans_eq
      (by unfold longCost; ring))

theorem exchange_step_le (T : Stored.Packed F s Z) (rate : Rate R hq B δ)
    (pos : 0 < B) (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W)
    (hw : W ⊆ Z) (gain : Gain A s t) :
    ((exchange R hq t W T).2:ℝ) ≤ 12*perPanel n r B δ * roundsAt r (distance s t) := by
  have eq : batches s t Z W = roundsAt r (distance s t) := roundsAt_spec h g hw gain
  have he : 1 ≤ roundsAt r (distance s t) := by
    unfold roundsAt
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h' : (1:ℝ) ≤ roundsAt r (distance s t) := by exact_mod_cast he
  have co := exchange_le R hq rate pos ad h g T
  rw [eq] at co
  have pos' : 0 ≤ perPanel n r B δ := by unfold perPanel; positivity
  linarith only [co,mul_le_mul_of_nonneg_left h' pos']

end UMP.UnitRestore
