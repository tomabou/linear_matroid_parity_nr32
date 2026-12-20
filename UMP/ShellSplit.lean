import Init

/-!
# Weighted splitting (§5.3, §5.5)

A `Split` is an actual history of restrictions of a comparison domain.
A terminal bin may stand for arbitrarily many isolated columns. `cut` releases
one such bin, and `fork` copies the lighter continuing domain. An n-way split
is implemented by folding `fork` from a heaviest child; `attach_cost` proves
the exact cost of each such attachment. All arithmetic is over naturals.
-/
namespace UMP.Shell

inductive Split where
  | stop (weight : Nat)
  | cut (rest : Split) (discard : Nat)
  | fork (left right : Split)
deriving Repr

namespace Split

/-- Sum of the static column weights, including any terminal releases. -/
def weight : Split → Nat
  | .stop w => w
  | .cut a z => a.weight + z
  | .fork a b => a.weight + b.weight

/-- Number of terminal bins, not the number of original columns. -/
def bins : Split → Nat
  | .stop _ => 1
  | .cut a _ => a.bins + 1
  | .fork a b => a.bins + b.bins

/-- Total mass copied to light subproblems. -/
def moves : Split → Nat
  | .stop _ => 0
  | .cut a _ => a.moves
  | .fork a b => a.moves + b.moves + min a.weight b.weight

theorem attach_cost (a b : Split) (h : b.weight ≤ a.weight) :
    (fork a b).moves = a.moves + b.moves + b.weight := by
  simp [moves, Nat.min_eq_right h]

theorem bins_pos (a : Split) : 0 < a.bins := by
  induction a <;> simp only [bins] <;> omega

private theorem leaf_budget (k w b L W : Nat)
    (hb : b ≤ 2 ^ L) (hw : 2 ^ k * w ≤ W) :
    b * (k * w) ≤ b * (L * w) + W := by
  by_cases h : k ≤ L
  · exact Nat.le_trans (Nat.mul_le_mul_left b (Nat.mul_le_mul_right w h)) (Nat.le_add_right _ _)
  · let j := k - L
    have hj : k = L + j := by unfold j; omega
    have ht : b * j ≤ 2 ^ k := by
      calc
        b * j ≤ 2 ^ L * 2 ^ j := Nat.mul_le_mul hb (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ k := by rw [← Nat.pow_add, ← hj]
    have haux := Nat.le_trans (Nat.mul_le_mul_right w ht) hw
    rw [hj]
    grind

/-- An integer replacement for the entropy estimate. `k` counts the copies
above the current subtree. A terminal bin of weight w gets a surplus W/b,
allocated by first multiplying both sides by the bin bound b. -/
theorem budget (a : Split) (b L W : Nat) (hb : b ≤ 2 ^ L)
    (k : Nat) (hw : 2 ^ k * a.weight ≤ W) :
    b * (a.moves + k * a.weight) ≤ b * (L * a.weight) + a.bins * W := by
  induction a generalizing k with
  | stop w =>
    simp only [weight, moves, bins, Nat.zero_add, Nat.one_mul] at *
    exact leaf_budget k w b L W hb hw
  | cut a z ih =>
    simp only [weight, moves, bins] at *
    have h₁ := ih k (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hw)
    have h₂ := leaf_budget k z b L W hb
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hw)
    grind
  | fork a c iha ihc =>
    simp only [weight, moves, bins] at *
    by_cases h : c.weight ≤ a.weight
    · rw [Nat.min_eq_right h]
      have h₁ := iha k (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hw)
      have h₂ := ihc (k+1) (by
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hw)
      grind
    · rw [Nat.min_eq_left (by omega)]
      have h₁ := iha (k+1) (by
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hw)
      have h₂ := ihc k (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hw)
      grind

/-- No \log N factor even if the number of retired singleton columns is huge. -/
theorem moves_of_bins (a : Split) {b L : Nat} (h₁ : a.bins ≤ b) (h₂ : b ≤ 2 ^ L) :
    a.moves ≤ (L + 1) * a.weight := by
  have g := a.budget b L a.weight h₂ 0 (by simp)
  simp only [Nat.zero_mul, Nat.add_zero] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_lt_of_le a.bins_pos h₁)
  have h₃ := Nat.mul_le_mul_right a.weight h₁
  grind

theorem moves_log (a : Split) {b : Nat} (h : a.bins ≤ b) :
    a.moves ≤ (b.log2 + 2) * a.weight := by
  have hb : 0 < b := Nat.lt_of_lt_of_le a.bins_pos h
  have ht : b < 2 ^ (b.log2 + 1) := (Nat.log2_lt (by omega : b ≠ 0)).mp (by omega)
  exact a.moves_of_bins h (Nat.le_of_lt ht)

/-- A polynomial number of nontrivial branches yields a rank-only logarithm.
Here k is an absolute constant. -/
theorem moves_rank (a : Split) {r k : Nat} (h : a.bins ≤ (r+2)^k) :
    a.moves ≤ (k * ((r+2).log2 + 1) + 1) * a.weight := by
  have ht : r+2 < 2 ^ ((r+2).log2 + 1) :=
    (Nat.log2_lt (by omega : r + 2 ≠ 0)).mp (by omega)
  apply a.moves_of_bins h
  rw [Nat.mul_comm k, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt ht) k

end Split
end UMP.Shell
