import UMP.UnitLaterBound

/-! # Uniform bound for the continuation -/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)
open HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static.Stream.Prune
open HI.Face.Stair.Logged.Compact
open Real

/-- Charge the part depending on the width only once per search.
For `m = floor(log₂ n / r)`, the second summand is at most √r log₂ n. -/
noncomputable def rankFactor (m r : ℕ) (ε : ℝ) :=
  (r:ℝ)^((3:ℝ)/2+ε) + (m:ℝ)*r*√(r:ℝ)

theorem rankFactor_base (m r : ℕ) (ε : ℝ) :
    (r:ℝ)^((3:ℝ)/2+ε) ≤ rankFactor m r ε :=
  le_add_of_nonneg_right (by positivity)

theorem rankFactor_le {ε : ℝ} (hr : 0 < r) (he : 0 < ε) (m : ℕ) :
    rankFactor m r ε ≤ ((m:ℝ)+1) * (r:ℝ)^((3:ℝ)/2+ε) := by
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : (r:ℝ)*√(r:ℝ) ≤ (r:ℝ)^((3:ℝ)/2+ε) := by
    calc
      _ = (r:ℝ)^((3:ℝ)/2) := by
        rw [show (3:ℝ)/2 = 1+1/2 by norm_num,
          Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  unfold rankFactor
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

/-- The same constant works for all depth bounds. -/
theorem absorb {ε : ℝ} (pos : 0 < C) (hd : 0 ≤ δ) (lt : δ < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) {n r : ℕ}, 0 < r →
      total C δ m n r ≤ K * (↑(2*n) : ℝ) * rankFactor m r ε := by
  obtain ⟨L,hL,h⟩ := Carry.longCost_absorb pos hd lt
  obtain ⟨V,hV,t⟩ := scalarLoop_absorb pos hd lt
  have c : 0 < coefficient := by unfold coefficient; positivity
  let B := 3*coefficient*L + V
  let K := max B 3500000
  refine ⟨K,by unfold K; positivity,?_⟩
  intro m n r hr
  have a := mul_le_mul_of_nonneg_left (h (n:=n) hr) (show 0 ≤ 3*coefficient by positivity)
  have b : B * (↑(2*n) : ℝ) * (r:ℝ)^((3:ℝ)/2+ε) ≤
      K * (↑(2*n) : ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
    gcongr
    exact le_max_left _ _
  have w : 7000000*(m:ℝ)*n*r*√(r:ℝ) ≤ K * (↑(2*n) : ℝ) * ((m:ℝ)*r*√(r:ℝ)) := by
    calc
      _ = 3500000 * (↑(2*n) : ℝ) * ((m:ℝ)*r*√(r:ℝ)) := by push_cast; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  unfold B at b
  unfold total rankFactor
  linarith only [a,t (n := n) hr,b,w]

end UMP.UnitLater
