import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Length and deficit estimates (Section 1.7)

Index successful gains by their remaining deficit q, padding unused positions by
length zero. The only input from the matching argument is the pointwise inequality
q * length(q) ≤ r. Neither the length sum nor the square-root sum is assumed.
-/

open Finset Real
noncomputable section
namespace UMP.Cost

def logFactor (r : ℕ) : ℝ := 1 + Real.log r

theorem logFactor_ge_one {r : ℕ} (hr : 0 < r) : 1 ≤ logFactor r := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact le_add_of_nonneg_right (Real.log_nonneg h)

theorem harmonic_bound (r : ℕ) :
    ∑ i ∈ Icc 1 r, (1 : ℝ) / i ≤ logFactor r := by
  induction r with
  | zero => simp [logFactor]
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst r
      simp [logFactor]
    have hu : Icc 1 (r+1) = insert (r + 1) (Icc 1 r) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    have h : (0 : ℝ) < r := by exact_mod_cast hr
    have h' : (0 : ℝ) < r + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h h')
    rw [Real.log_div h.ne' h'.ne'] at hlog
    have hfrac : (r : ℝ) / (r + 1) - 1 = -(1 / (r + 1)) := by
      field_simp
      ring
    rw [hfrac] at hlog
    rw [hu, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    unfold logFactor at ih ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linarith

def multiplicity (r : ℕ) (len : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((Icc 1 r).filter fun q => len q = d).card

/-- All candidate short lengths, including unused even ones. -/
def short (r : ℕ) : Finset ℕ := (Icc 1 r).filter fun d => 3 ≤ d ∧ d*d < r

def tail (r : ℕ) (len : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 r).filter fun q => r ≤ len q * len q

def Deficit (r : ℕ) (len : ℕ → ℕ) : Prop :=
  ∀ q ∈ Icc 1 r, q * len q ≤ r

variable {r : ℕ} {len : ℕ → ℕ}

theorem multiplicity_bound (h : Deficit r len) (d : ℕ) (hd : 0 < d) :
    d * multiplicity r len d ≤ r := by
  have hs : ((Icc 1 r).filter fun q => len q = d) ⊆ Icc 1 (r / d) := by
    intro q hq
    obtain ⟨hm, he⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (Nat.le_div_iff_mul_le hd).mpr
      (by simpa only [← he] using h q hm)⟩
  have hcard : multiplicity r len d ≤ r / d := by
    simpa [multiplicity, Nat.card_Icc] using card_le_card hs
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hd).mp hcard

theorem length_sum_bound (h : Deficit r len) :
    ∑ q ∈ Icc 1 r, (len q : ℝ) ≤ (r : ℝ) * logFactor r := by
  calc
    _ ≤ ∑ q ∈ Icc 1 r, (r : ℝ) * (1 / (q : ℝ)) := by
      apply sum_le_sum
      intro q hq
      have hq' : (0 : ℝ) < q := by
        exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hq', mul_comm]
      exact_mod_cast h q hq
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound r) (by positivity)

/-- Each deficit belongs to at most one bucket. -/
theorem length_sum_fibers (S : Finset ℕ) (h : Deficit r len) :
    ∑ d ∈ S, (d : ℝ) * multiplicity r len d ≤ (r : ℝ) * logFactor r := by
  apply le_trans _ (length_sum_bound h)
  simp_rw [multiplicity, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q _
  rw [sum_mul_boole]
  split <;> simp

theorem short_weight_bound (h : Deficit r len) :
    ∑ d ∈ short r, (d : ℝ) * (1 + (multiplicity r len d : ℝ)) ≤
      2 * r * logFactor r := by
  have hu : ∑ d ∈ short r, (d : ℝ) ≤ (r : ℝ) * logFactor r := by
    calc
      _ ≤ ∑ d ∈ short r, (r : ℝ) * (1 / d) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hm, _, hd2⟩ := mem_filter.mp hd
        have hd' : (0 : ℝ) < d := by
          exact_mod_cast (show 0 < d from (mem_Icc.mp hm).1)
        rw [← mul_div_assoc, mul_one, le_div_iff₀ hd']
        exact_mod_cast hd2.le
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (harmonic_bound r)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  simp_rw [mul_add, mul_one, sum_add_distrib]
  linarith [length_sum_fibers (short r) h]

/-- A scaled form of Young's inequality used instead of Cauchy-Schwarz. -/
private theorem root_trade {x b d : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hd : 0 < d) :
    √x ≤ (d * x) / b + b * (1 / d) := by
  have hxx := Real.sq_sqrt hx
  have hs := sq_nonneg (d * √x - b)
  have hpos : 0 ≤ d * √x * b := by positivity
  field_simp
  nlinarith [congrArg (fun z : ℝ => d^2 * z) hxx]

/-- The square-root sum that controls the total cost of the short phases. -/
theorem root_sum_bound (hr : 0 < r) (h : Deficit r len) :
    ∑ d ∈ short r, √(1 + (multiplicity r len d : ℝ)) ≤
      3 * √(r : ℝ) * logFactor r := by
  have hb : 0 < √(r : ℝ) := by positivity
  calc
    _ ≤ ∑ d ∈ short r, ((d : ℝ) * (1 + (multiplicity r len d : ℝ)) / √(r : ℝ)
        + √(r : ℝ) * (1 / d)) := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      exact root_trade (by positivity) hb (by positivity)
    _ ≤ 2 * r * logFactor r / √(r : ℝ) + √(r : ℝ) * logFactor r := by
      have hdiv (f : ℕ → ℝ) : (∑ i ∈ short r, f i / √(r : ℝ)) =
          (∑ i ∈ short r, f i) / √(r : ℝ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [sum_add_distrib, hdiv, ← mul_sum]
      refine add_le_add (div_le_div_of_nonneg_right (short_weight_bound h) hb.le) ?_
      apply mul_le_mul_of_nonneg_left _ hb.le
      apply le_trans _ (harmonic_bound r)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by
      field_simp
      nlinarith [congrArg (fun z : ℝ => z * logFactor r) (Real.sq_sqrt (Nat.cast_nonneg r))]

theorem phase_count_bound (hr : 0 < r) (h : Deficit r len) :
    ((short r).card : ℝ) ≤ 3 * √(r : ℝ) * logFactor r := by
  calc
    _ = ∑ _d ∈ short r, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply le_trans _ (root_sum_bound hr h)
      apply sum_le_sum
      intro d _
      rw [Real.one_le_sqrt]
      simp

theorem tail_count_bound (hr : 0 < r) (h : Deficit r len) :
    ((tail r len).card : ℝ) ≤ √(r : ℝ) * logFactor r := by
  have hb : 0 < √(r : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = ∑ _q ∈ tail r len, √(r : ℝ) := by simp
    _ ≤ ∑ q ∈ tail r len, (len q : ℝ) := by
      apply sum_le_sum
      intro q hq
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by rw [sq]; exact_mod_cast (mem_filter.mp hq).2⟩
    _ ≤ ∑ q ∈ Icc 1 r, (len q : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      apply le_trans (length_sum_bound h)
      rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg r)]

/-- Number of ordinary dictionary searches, including final failure. -/
def searchBudget (r : ℕ) (len : ℕ → ℕ) : ℝ :=
  1 + ((short r).card : ℝ) + (tail r len).card

/-- An additional block for each group of sqrt(r) pivot rows.
One partial block at each restart has already been counted in searchBudget. -/
def rebuildBudget (r : ℕ) (len : ℕ → ℕ) : ℝ :=
  searchBudget r len + (∑ q ∈ Icc 1 r, ((len q : ℝ) + 1)) / √(r : ℝ)

theorem searchBudget_bound (hr : 0 < r) (h : Deficit r len) :
    searchBudget r len ≤ 5 * √(r : ℝ) * logFactor r := by
  have hb : (1 : ℝ) ≤ √(r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have hunit := one_le_mul_of_one_le_of_one_le hb (logFactor_ge_one hr)
  unfold searchBudget
  linarith [phase_count_bound hr h, tail_count_bound hr h]

theorem rebuildBudget_bound (hr : 0 < r) (h : Deficit r len) :
    rebuildBudget r len ≤ 7 * √(r : ℝ) * logFactor r := by
  have hb : (0 : ℝ) < √(r : ℝ) := by positivity
  have hx : (∑ q ∈ Icc 1 r, ((len q : ℝ) + 1)) / √(r : ℝ) ≤
      2 * √(r : ℝ) * logFactor r := by
    rw [div_le_iff₀ hb, sum_add_distrib, mul_right_comm, mul_assoc (2:ℝ),
      Real.mul_self_sqrt (Nat.cast_nonneg r)]
    have hh : (r : ℝ) ≤ r * logFactor r :=
      le_mul_of_one_le_right (by positivity) (logFactor_ge_one hr)
    have hh' : ∑ _q ∈ Icc 1 r, (1 : ℝ) = r := by simp
    linarith [length_sum_bound h]
  unfold rebuildBudget
  linarith [searchBudget_bound hr h]

/-- Explicit uniform constant for absorbing powers of log into an arbitrary rpow slack. -/
theorem logFactor_absorb (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ}, 0 < r →
      (logFactor r) ^ (p+1) ≤ K * (r : ℝ) ^ η := by
  let z : ℝ := η / (↑(p+1 : ℕ) : ℝ)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨(1 + 1 / z) ^ (p+1), by positivity, ?_⟩
  intro r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hv : logFactor r ≤ (1 + 1 / z) * (r : ℝ) ^ z := by
    unfold logFactor
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow hr' hz.le)
      (Real.log_le_rpow_div (Nat.cast_nonneg r) hz)
  have hprod : z * (↑(p+1 : ℕ) : ℝ) = η := by
    unfold z
    exact div_mul_cancel₀ _ (by positivity)
  have hl : 0 ≤ logFactor r := le_trans zero_le_one (logFactor_ge_one hr)
  calc
    _ ≤ ((1 + 1 / z) * (r : ℝ) ^ z) ^ (p+1) := pow_le_pow_left₀ hl hv _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg r), hprod]

end UMP.Cost

