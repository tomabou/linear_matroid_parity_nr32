import UMP.UnitBatch

/-!
# Ceil square-root buffering of the full dictionary

The measure includes the pending-read RAM kernel allowance, rectangular
product work, one base addition per cell at each flush, and final packing
of the full r by 2n table. This is a bound on these operations only.
-/
namespace UMP.UnitBatch
open UnitPhase UnitPhase.Buffered Dictionary Augment Virtual Finset
open scoped Real
variable {F : Type} {q k r n b : ℕ}

/-- A column snapshot, including failures. Multiply by two per offered pair. -/
theorem column_bound {B : Table F r n} {m : ℕ} {W : ℝ} (ok : Buffer.Valid B b m W) :
    r * Buffer.readOps B.pending ≤ 2 * r * b :=
  (Nat.mul_le_mul_left r ok.read_bound).trans (le_of_eq (by ring))

/-- A per-run measure, not yet a bill for an enclosing command. -/
def Output.work (z : Output F r n) :=
  8*z.probes + z.products + z.flushes*r*(n*2) + r*(n*2)

theorem ceil_bounds (hr : 0 < r) (hn : r ≤ n*2) :
    rootUp r ^ 2 ≤ 4*r ∧ (rootUp r:ℝ) ≤ 2*√r ∧
    (r:ℝ) / (rootUp r:ℝ) + 1 ≤ 2 * √r ∧
    Cost.shape r (↑(n*2):ℝ) ((rootUp r:ℝ)^2) ≤ 9 * r * (↑(n*2):ℝ) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r:ℝ) ≤ (↑(n*2):ℝ) := by exact_mod_cast hn
  have hr1 : (1:ℝ) ≤ √r := Real.one_le_sqrt.mpr hr'
  have upper : (rootUp r:ℝ) ≤ 2*√r := by
    rw [rootUp_eq hr]
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (r:ℝ))]
  have lower : √(r:ℝ) ≤ (rootUp r:ℝ) := by
    rw [rootUp_eq hr]
    exact Nat.le_ceil _
  have sq : (rootUp r:ℝ)^2 ≤ 4*r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r)]
  refine ⟨by exact_mod_cast sq, upper, ?_, ?_⟩
  · have h : (r:ℝ) / (rootUp r:ℝ) ≤ √r := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < rootUp r)]
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg r), mul_le_mul_of_nonneg_left lower
        (Real.sqrt_nonneg (r:ℝ))]
    linarith
  · unfold Cost.shape
    nlinarith only [mul_le_mul_of_nonneg_left sq
      (show (0:ℝ) ≤ r + (↑(n*2):ℝ) by positivity), mul_le_mul_of_nonneg_left hn'
        (Nat.cast_nonneg (α:=ℝ) r)]

theorem flush_bound (hb : 0 < b) {z : Output F r n} (hz : z.flushes = 2*z.chosen.card / b + 1)
    (hl : 2*z.chosen.card ≤ r) : (z.flushes:ℝ) ≤ (r:ℝ)/b + 1 := by
  rw [hz,Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.div_mul_le_self (2*z.chosen.card) b).trans hl

theorem uniform (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := finish p R hq A
      Result A z ∧
      z.reads = 2*r*n + 2*(n*2)*z.chosen.card ∧
      z.flushes = 2*z.chosen.card / rootUp r + 1 ∧
      (z.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * √r * (r:ℝ)^δ := by
  obtain ⟨q,k,hq,R,C,hC,hb⟩ := Buffer.bounded_queue F hδ
  refine ⟨q,k,hq,R,67+18*C*(4:ℝ)^δ,by positivity,?_⟩
  intro r n A ha p z
  have hn : r ≤ n*2 := by
    have := Matrix.rank_le_card_width A
    simpa [ha.2] using this
  obtain ⟨hs,lo,hu,ht⟩ := ceil_bounds ha.1 hn
  have pos : 0 < rootUp r := Nat.succ_pos _
  have hw := (hb r (rootUp r) (n*2) (4*r) ha.1 pos hs).1
  obtain ⟨he,hr,hpr,hf,hco⟩ := finish_full p R hq A pos hw (by unfold Cost.shape; positivity)
  refine ⟨he,hr,hf,?_⟩
  obtain ⟨comp,_⟩ := he.2.2
  have fl : (z.flushes:ℝ) ≤ 2*√r := (flush_bound pos hf comp.independent.bound).trans hu
  have h1 : 1 ≤ (r:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast ha.1) hδ.le
  have hsq : (1:ℝ) ≤ √r := Real.one_le_sqrt.mpr (by exact_mod_cast ha.1)
  have hp : (z.probes:ℝ) ≤ 4 * (2*√r) * r * (↑(n*2):ℝ) := by
    calc
      _ ≤ 4 * (rootUp r:ℝ) * r * (↑(n*2):ℝ) := by exact_mod_cast hpr
      _ ≤ _ := by gcongr
  have prod : (z.products:ℝ) ≤ 2 * √r *
      (C * ((4:ℝ)^δ * (r:ℝ)^δ) * (9*r*(↑(n*2):ℝ))) := by
    rw [Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
      (Nat.cast_nonneg _)] at hco
    apply hco.trans
    unfold Cost.shape at *
    gcongr
  change (↑(8*z.probes + z.products + z.flushes*r*(n*2) + r*(n*2)):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul r (n*2)]
  calc
    _ ≤ 8*(4 * (2*√r) * r * (↑(n*2):ℝ)) +
        2 * √r * (C * ((4:ℝ)^δ * (r:ℝ)^δ) * (9*r*(↑(n*2):ℝ))) +
        2*√r*r*(↑(n*2):ℝ) + r*(↑(n*2):ℝ) := by gcongr
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ 67 * √(r:ℝ) * r * (↑(n*2):ℝ)),
        mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (r:ℝ) * (↑(n*2):ℝ))]

end UMP.UnitBatch
