import UMP.CostPanel

/-!
# From the component budgets to the global exponent (Section 9.3)

The theorem is an accounting implication. Its input records nonnegative operation
counts for a single execution together with the separate local bounds. The deficit
constraint, per-panel inventory and operation bounds must be established for that
execution. No big-O statement or aggregate short-phase estimate is assumed.
-/

open Finset Real
noncomputable section
namespace UMP.Cost

/-- Arithmetic data to be supplied by the measured execution, with padded lengths
indexed by the number of gains remaining before each step. -/
structure Ledger (r N : ℕ) (C δ : ℝ) (p : ℕ) where
  len : ℕ → ℕ
  deficit : Deficit r len
  setup : ℕ
  search : ℕ
  rebuild : ℕ
  shortWork : ℕ → ℕ
  setup_le : (setup : ℝ) ≤ C * scale r δ p * N * r * √(r:ℝ)
  search_le : (search : ℝ) ≤ C * N * r * searchBudget r len
  rebuild_le : (rebuild : ℝ) ≤ C * scale r δ p * N * r * rebuildBudget r len
  byPhase : ∀ d ∈ short r, ∃ P : Phase r N d (multiplicity r len d) C δ p,
    (shortWork d : ℝ) ≤ P.total

namespace Ledger

variable {r N p : ℕ} {C δ : ℝ}

/-- Counts every billed operation, including the ordinary final failed search. -/
def total (l : Ledger r N C δ p) : ℝ :=
  (l.setup:ℝ) + l.search + l.rebuild + ∑ d ∈ short r, (l.shortWork d : ℝ)

theorem short_sum_le (l : Ledger r N C δ p) (hC : 0 < C) (hr : 0 < r) :
    ∑ d ∈ short r, (l.shortWork d : ℝ) ≤
    (4*C+75*C^2) * scale r δ p * N * r * (3 * √(r:ℝ) * logFactor r) := by
  have hl := logFactor_ge_one hr
  have hs : 0 ≤ scale r δ p := by unfold scale; positivity
  calc
    _ ≤ ∑ d ∈ short r, (4*C+75*C^2) * scale r δ p * N * r *
        √(1+(multiplicity r l.len d:ℝ)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨P, hp⟩ := l.byPhase d hd
      obtain ⟨hd', hdr⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact hp.trans (P.total_le hC hr hd' hdr (multiplicity_bound l.deficit d hd'))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (root_sum_bound hr l.deficit) (by positivity)

/-- Explicit all-rank estimate prior to absorbing the logarithmic overhead. -/
theorem before_absorption (l : Ledger r N C δ p) (hC : 0 < C)
    (hr : 0 < r) (hδ : 0 ≤ δ) :
    l.total ≤ (25*C + 225*C^2) * N * (r:ℝ)^((3:ℝ)/2 + δ) * logFactor r ^ (p+1) := by
  have hl := logFactor_ge_one hr
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : 1 ≤ scale r δ p :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hr1 hδ) (one_le_pow₀ hl)
  have hs0 : 0 < scale r δ p := lt_of_lt_of_le zero_lt_one hs
  have hsetup : (l.setup:ℝ) ≤ C * scale r δ p * N * r * √(r:ℝ) * logFactor r :=
    l.setup_le.trans (le_mul_of_one_le_right (by positivity) hl)
  have hsearch : (l.search:ℝ) ≤
      C * scale r δ p * N * r * (5 * √(r:ℝ) * logFactor r) := by
    apply le_trans l.search_le
    have he : C * N * r ≤ C * scale r δ p * N * r := by
      have ht : C ≤ C * scale r δ p := le_mul_of_one_le_right hC.le hs
      gcongr
    have hx : 0 ≤ searchBudget r l.len := by unfold searchBudget; positivity
    exact mul_le_mul he (searchBudget_bound hr l.deficit) hx (by positivity)
  have hrebuild : (l.rebuild : ℝ) ≤
      C * scale r δ p * N * r * (7 * √(r:ℝ) * logFactor r) :=
    l.rebuild_le.trans (mul_le_mul_of_nonneg_left (rebuildBudget_bound hr l.deficit)
      (by positivity))
  have heq : (r:ℝ)^((3:ℝ)/2 + δ) = (r:ℝ) * √(r:ℝ) * (r:ℝ)^δ := by
    have hr0 : 0 < (r:ℝ) := by positivity
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,
      Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one, Real.sqrt_eq_rpow]
  unfold total
  rw [heq, pow_succ (logFactor r) p]
  have hshort := l.short_sum_le hC hr
  unfold scale at hsetup hsearch hrebuild hshort
  linarith only [hsetup, hsearch, hrebuild, hshort]

end Ledger

/-- For a fixed overhead degree p and slack δ < ε, choose one constant for all
input sizes, all admissible length profiles, and all admissible operation counts. -/
theorem total_bound (p : ℕ) {δ ε C : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r N : ℕ} (_ : 0 < r) (l : Ledger r N C δ p),
      l.total ≤ K * N * (r : ℝ) ^ ((3 : ℝ)/2 + ε) := by
  obtain ⟨K, hK, hKL⟩ := logFactor_absorb p (sub_pos.mpr hδε)
  refine ⟨(25*C + 225*C^2)*K, by positivity, ?_⟩
  intro r N hr l
  have hr0 : 0 < (r:ℝ) := by positivity
  apply le_trans (l.before_absorption hC hr hδ)
  calc
    _ ≤ (25*C + 225*C^2) * N * (r:ℝ)^((3:ℝ)/2 + δ) * (K * (r:ℝ)^(ε-δ)) :=
      mul_le_mul_of_nonneg_left (hKL hr) (by positivity)
    _ = _ := by
      rw [show (3:ℝ)/2 + ε = ((3:ℝ)/2 + δ) + (ε-δ) by ring, Real.rpow_add hr0 ((3:ℝ)/2+δ) (ε-δ)]
      ring

end UMP.Cost
