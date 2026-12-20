import UMP.UnitProgram

/-!
# The dependence on input width

In the search estimate `FitsSize n r h`, `n` counts pairs and `h` is
an analysis parameter. No field enumeration or program input is needed
to choose it. Both the base-two logarithm and the division on natural numbers
round down.
-/

namespace UMP.UnitSearch

/-- For positive `n,r`, this is the floor of `log₂(n) / r`. -/
def widthIndex (n r : ℕ) := Nat.log 2 n / r

theorem fits_widthIndex {n r : ℕ} (hr : 0 < r) :
    FitsSize n r (widthIndex n r) := by
  unfold FitsSize UnitAlphabet.depth widthIndex
  have hw : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  calc
    32*n ≤ 2^5 * 2^(Nat.log 2 n + 1) := Nat.mul_le_mul_left _ hw.le
    _ = 2^(5+(Nat.log 2 n + 1)) := (pow_add _ 5 (Nat.log 2 n + 1)).symm
    _ ≤ 2^((6+2*(Nat.log 2 n / r))*r) := by
      apply Nat.pow_le_pow_right (by decide)
      have h1 := Nat.mod_add_div (Nat.log 2 n) r
      have h2 := Nat.mod_lt (Nat.log 2 n) hr
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (_ / r) r]
      omega

theorem fits_of_width_le {n r c : ℕ} (hr : 0 < r) (hw : n ≤ 2^(c*r)) :
    FitsSize n r c := by
  unfold FitsSize UnitAlphabet.depth
  calc
    32*n ≤ 2^5 * 2^(c*r) := Nat.mul_le_mul_left _ hw
    _ = 2^(5+c*r) := by rw [pow_add]
    _ ≤ 2^((6+2*c)*r) := Nat.pow_le_pow_right (by decide) (by
      rw [Nat.add_mul, Nat.mul_assoc]; omega)

/-- Keep the logarithmic term separate from the multiplication slack. -/
theorem widthIndex_factor (n r : ℕ) (ε : ℝ) :
    UnitLater.rankFactor (widthIndex n r) r ε ≤
      (r:ℝ)^((3:ℝ)/2+ε) + (↑(Nat.log 2 n):ℝ)*Real.sqrt r := by
  have h : (↑(widthIndex n r):ℝ) * r ≤ (↑(Nat.log 2 n):ℝ) := by
    unfold widthIndex
    exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) r
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

end UMP.UnitSearch

namespace UMP
open UnitCost

/-- One deterministic program and one positive constant for all admissible
inputs. For all widths we state both a multiplicative bound and the
sharper additive estimate. The second conjunct specializes the same
witnesses to every class `n ≤ 2^(c*r)`. -/
def AnyFieldSpec (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (p : Program F) (K : ℝ), 0 < K ∧
    (∀ r n : ℕ, ∀ A : PairMatrix F r n, Admissible A →
      Solves p A (K * ((↑(UnitSearch.widthIndex n r):ℝ) + 1)) ε ∧
      ((p.run A ()).2:ℝ) ≤ K * (↑(2*n):ℝ) *
        ((r:ℝ)^((3:ℝ)/2+ε) + (↑(Nat.log 2 n):ℝ)*Real.sqrt r)) ∧
    ∀ c r n : ℕ, ∀ A : PairMatrix F r n, Admissible A →
      n ≤ 2^(c*r) → Solves p A (K * ((c:ℝ)+1)) ε

end UMP
