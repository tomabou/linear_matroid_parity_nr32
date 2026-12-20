import UMP.CostSum

/-!
# Numerical and short phase budgets (Sections 5–8)

The real quantity T is one plus the number of successful gains at the given
distance. The extra one pays for initialization and for the final failure. Widths
are physical capacities, not the number of labels ever emitted.

The formula for a bucket uses B = a / T + 1 as an upper bound for the number of
buckets. The buffer width ceil(sqrt(T)) lies between sqrt(T) and 2*sqrt(T).
All estimates below have explicit constants independent of rank and input width.
-/

open Finset Real
noncomputable section
namespace UMP.Cost

/-- Area and perimeter contribution of a single panel. -/
def shape (a c T : ℝ) := a * c + (a+c) * T

/-- Event count times work per event, cursor advances, existence checks, cursor
initialization, and flushes including the final partial flush in every bucket. -/
def bucketWork (a c T L : ℝ) : ℝ :=
  let B := a / T + 1
  let s := min a T
  let F := B*T + a*L + T
  (F*(s+c) + (c*F + a*(c*L + T)) + B*c*T + B*(c*L + T)) * √T +
    (B + F / √T) * (T*(s+c))

/-- The numerical summation in (8.3). -/
theorem bucketWork_le {a c T L : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hT : 1 ≤ T) (hL : 1 ≤ L) :
    bucketWork a c T L ≤ 24 * L * √T * shape a c T := by
  let B := a / T + 1
  let s := min a T
  let F := B*T + a*L + T
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hb : 0 < B := by unfold B; positivity
  have hs : 0 < s := by unfold s; positivity
  have hf : 0 < F := by unfold F; positivity
  have hsh : 0 < shape a c T := by unfold shape; positivity
  have hbt : B*T = a+T := by
    unfold B
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
  have hs1 : s ≤ a := min_le_left _ _
  have hs2 : s ≤ T := min_le_right _ _
  have hfl : F ≤ 2 * L * (a+T) := by
    unfold F
    rw [hbt]
    linarith only [mul_le_mul_of_nonneg_left hL ha0.le, mul_le_mul_of_nonneg_left hL ht.le]
  have hbase : (a+T) * (s+c) ≤ 2 * shape a c T := by
    unfold shape
    linarith only [mul_le_mul_of_nonneg_left hs1 ht.le, mul_le_mul_of_nonneg_left hs2 ha0.le,
      mul_nonneg ha0.le hc0.le, mul_nonneg ht.le hc0.le]
  have hwork : F*(s+c) ≤ 4*L*shape a c T := by
    calc
      _ ≤ (2*L*(a+T))*(s+c) := by gcongr
      _ = 2*L*((a+T)*(s+c)) := by ring
      _ ≤ 2*L*(2*shape a c T) := by gcongr
      _ = _ := by ring
  have hcursor : c*F ≤ 4*L*shape a c T := by
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) hf.le) hwork
  have htest : a*(c*L + T) ≤ L*shape a c T := by
    unfold shape
    linarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg ha0.le ht.le),
      mul_nonneg hl.le (mul_nonneg hc0.le ht.le)]
  have hdisj : B*c*T ≤ shape a c T := by
    rw [mul_right_comm, hbt]
    unfold shape
    linarith [mul_nonneg ha0.le ht.le]
  have hdisj' := le_trans hdisj (le_mul_of_one_le_left hsh.le hL)
  have hinit : B*(c*L + T) ≤ 2*L*shape a c T := by
    have hbc : B*c ≤ shape a c T :=
      le_trans (le_mul_of_one_le_right (by positivity) hT) hdisj
    have htt : B*T ≤ shape a c T :=
      le_trans (le_mul_of_one_le_right (by positivity) hc)
        (by rw [mul_right_comm]; exact hdisj)
    linarith [mul_le_mul_of_nonneg_left hbc hl.le,
      le_trans htt (le_mul_of_one_le_left hsh.le hL)]
  have hraw : F*(s+c) + (c*F + a*(c*L + T)) + B*c*T + B*(c*L + T) ≤
      12*L*shape a c T := by linarith only [hwork, hcursor, htest, hdisj', hinit, mul_pos hl hsh]
  have hflush : (B + F / √T) * (T*(s+c)) ≤ 8*L*√T*shape a c T := by
    have hsum : B*T ≤ F := by
      unfold F
      linarith [mul_pos ha0 hl]
    have hx := le_trans (mul_le_mul_of_nonneg_right hsum (add_pos hs hc0).le) hwork
    have hsqrt : 1 ≤ √T := Real.one_le_sqrt.mpr hT
    have hy := le_mul_of_one_le_right (show 0 ≤ 4*L*shape a c T by positivity) hsqrt
    have he : F / √T * (T*(s+c)) = F*(s+c)*√T := by
      have ha' : T / √T = √T :=
        (div_eq_iff (Real.sqrt_pos.mpr ht).ne').mpr (Real.mul_self_sqrt ht.le).symm
      calc
        _ = F*(s+c)*(T/√T) := by ring
        _ = _ := by rw [ha']
    rw [add_mul, he]
    linarith only [hx, hy, mul_le_mul_of_nonneg_right hwork (Real.sqrt_nonneg T)]
  change (F*(s+c) + (c*F + a*(c*L + T)) + B*c*T + B*(c*L + T)) * √T +
      (B + F / √T) * (T*(s+c)) ≤ _
  linarith only [hflush, mul_le_mul_of_nonneg_right hraw (Real.sqrt_nonneg T),
    mul_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg T)) hsh.le]

/-- The geometric epoch argument for unknown T, with an explicit constant.
The last capacity is 2^n, so this pays for all smaller capacities as well. -/
theorem epoch_roots (n : ℕ) :
    ∑ i ∈ range (n+1), √((2:ℝ)^i) ≤ 4 * √((2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ, Real.sqrt_mul (by positivity)]
    have hs : (4:ℝ) / 3 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg ((2:ℝ)^n))]

def scale (r : ℕ) (δ : ℝ) (p : ℕ) : ℝ := (r:ℝ)^δ * logFactor r ^ p

/-- One short phase with its measured operations and individual budget requirements.
The numerical budget is given per link before summation. -/
structure Phase (r N d t : ℕ) (C δ : ℝ) (p : ℕ) where
  levels : Finset ℕ
  a : ℕ → ℕ
  c : ℕ → ℕ
  positive : ∀ j ∈ levels, 0 < a j ∧ 0 < c j
  area : ∑ j ∈ levels, (a j : ℝ) * c j ≤ C * N * r
  perimeter : ∑ j ∈ levels, ((a j : ℝ) + c j) ≤ C * N
  publication : ℕ
  probes : ℕ
  sweeps : ℕ
  numerical : ℕ → ℕ
  publication_le : (publication : ℝ) ≤ C * scale r δ p * N * r
  probes_le : (probes : ℝ) ≤ C * scale r δ p * N * r * √(1 + (t:ℝ))
  sweeps_le : (sweeps : ℝ) ≤ C * scale r δ p * N * d * (1+(t:ℝ))
  numerical_le : ∀ j ∈ levels, (numerical j : ℝ) ≤
    C * ((r:ℝ)^δ) * (shape (a j) (c j) (1+t) * √(1+(t:ℝ)) +
      bucketWork (a j) (c j) (1+t) (logFactor r ^ p))

namespace Phase
variable {r N d t p : ℕ} {C δ : ℝ}

def total (P : Phase r N d t C δ p) : ℝ :=
  (P.publication : ℝ) + P.probes + P.sweeps + ∑ j ∈ P.levels, (P.numerical j : ℝ)

theorem panels_le (P : Phase r N d t C δ p) (hC : 0 < C) (hr : 0 < r)
    (ht : t ≤ r) :
    ∑ j ∈ P.levels, shape (P.a j) (P.c j) (1+t) ≤ 3*C*N*r := by
  unfold shape
  rw [sum_add_distrib, ← sum_mul]
  have ht' : 1+(t:ℝ) ≤ 2*(r:ℝ) := by
    have ht1 : (t:ℝ) ≤ r := by exact_mod_cast ht
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp := mul_le_mul P.perimeter ht' (by positivity) (by positivity)
  linarith [P.area]

theorem numerical_total_le (P : Phase r N d t C δ p) (hC : 0 < C) (hr : 0 < r)
    (ht : t ≤ r) :
    ∑ j ∈ P.levels, (P.numerical j : ℝ) ≤
      75*C^2 * scale r δ p * N * r * √(1 + (t:ℝ)) := by
  let T := 1 + (t:ℝ)
  let L := logFactor r ^ p
  have hL : 1 ≤ L := one_le_pow₀ (logFactor_ge_one hr)
  have hT : 1 ≤ T := by unfold T; simp
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  calc
    _ ≤ ∑ j ∈ P.levels, C * ((r:ℝ)^δ) * (25 * L * √T) *
          shape (P.a j) (P.c j) T := by
      apply sum_le_sum
      intro j hj
      obtain ⟨ha, hc⟩ := P.positive j hj
      have hb := bucketWork_le (show 1 ≤ (P.a j : ℝ) by exact_mod_cast ha)
        (show 1 ≤ (P.c j : ℝ) by exact_mod_cast hc) hT hL
      have hs : 0 ≤ shape (P.a j) (P.c j) T := by unfold shape; positivity
      apply le_trans (P.numerical_le j hj)
      rw [mul_assoc (C * ((r:ℝ)^δ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change shape (P.a j) (P.c j) T * √T + bucketWork (P.a j) (P.c j) T L ≤ _
      linarith [mul_le_mul_of_nonneg_right hL (mul_nonneg hs (Real.sqrt_nonneg T))]
    _ ≤ C * ((r:ℝ)^δ) * (25 * L * √T) * (3*C*N*r) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (P.panels_le hC hr ht) (by positivity)
    _ = _ := by unfold T L scale; ring

/-- Combine (8.2), (8.3), and the scalar and scan budgets in the same phase. -/
theorem total_le (P : Phase r N d t C δ p) (hC : 0 < C) (hr : 0 < r)
    (hd : 0 < d) (hdr : d ≤ r) (hdt : d*t ≤ r) :
    P.total ≤ (4*C+75*C^2) * scale r δ p * N * r * √(1 + (t:ℝ)) := by
  have ht : t ≤ r := le_trans (Nat.le_mul_of_pos_left t hd) hdt
  have hlog := logFactor_ge_one hr
  have hsc : 0 ≤ scale r δ p := by unfold scale; positivity
  have hscN : 0 ≤ C * scale r δ p * N := by positivity
  have hl : (d:ℝ)*(1+(t:ℝ)) ≤ 2*r := by
    have h1 : (d:ℝ) ≤ r := by exact_mod_cast hdr
    have h2 : (d:ℝ)*t ≤ r := by exact_mod_cast hdt
    linarith
  have hsqrt : 1 ≤ √(1 + (t:ℝ)) := Real.one_le_sqrt.mpr (by simp)
  have hunit := le_mul_of_one_le_right (show 0 ≤ C * scale r δ p * N * r by positivity) hsqrt
  unfold total
  linarith only [P.publication_le, P.probes_le, P.sweeps_le,
    P.numerical_total_le hC hr ht, mul_le_mul_of_nonneg_left hl hscN, hunit]

end Phase
end UMP.Cost
