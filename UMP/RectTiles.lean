import UMP.RectCost
import UMP.CostPanel

/-! Integer tile counts in the two cases of (8.1). -/
open Real Finset
noncomputable section
namespace UMP.Rect

def tileSide (a c b : ℕ) : ℕ := min (max a c) (b^2)

def tiles (a c b : ℕ) : ℕ :=
  if b^2 ≤ max a c then
    ⌈(a:ℝ)/(b:ℝ)^2⌉₊ * ⌈(c:ℝ)/(b:ℝ)^2⌉₊
  else ⌈(b:ℝ)/(⌈√(↑(max a c):ℝ)⌉₊ : ℝ)⌉₊

private theorem rounded_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (⌈x/y⌉₊:ℝ)*y ≤ x + y := by
  have h := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hx hy.le)).le hy.le
  rwa [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at h

theorem tile_area {a c b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (tiles a c b:ℝ) * (tileSide a c b:ℝ)^2 ≤ 2 * Cost.shape a c ((b:ℝ)^2) := by
  have hsum : (↑(max a c):ℝ) ≤ (a:ℝ)+c := by
    exact_mod_cast (show max a c ≤ a+c by omega)
  have hb' : 0 < (b:ℝ)^2 := by positivity
  unfold tiles tileSide Cost.shape
  by_cases h : b^2 ≤ max a c
  · rw [ite_eq_left h, min_eq_right h, Nat.cast_mul, Nat.cast_pow]
    have hh : (b:ℝ)^2 ≤ (a:ℝ)+c := le_trans (by exact_mod_cast h) hsum
    have h1 := rounded_product (Nat.cast_nonneg a) hb'
    have h2 := rounded_product (Nat.cast_nonneg c) hb'
    have hx := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [hx, mul_le_mul_of_nonneg_right hh hb'.le, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
      (Nat.cast_nonneg c)]
  · rw [ite_eq_right h, min_eq_left (Nat.le_of_not_ge h)]
    let s : ℝ := ↑(max a c)
    have hs : 0 < s := by unfold s; positivity
    have hsb : √s ≤ (b:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by unfold s; exact_mod_cast (Nat.le_of_not_ge h)⟩
    have hstep : (⌈(b:ℝ)/(⌈√s⌉₊:ℝ)⌉₊:ℝ)*√s ≤ 2*b := by
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg b) (Real.sqrt_pos.mpr hs)
        (Nat.le_ceil (√s))
      apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le_ceil h1))
        (Real.sqrt_nonneg s))
      exact (rounded_product (Nat.cast_nonneg b) (Real.sqrt_pos.mpr hs)).trans (by linarith)
    have hsmall : (⌈(b:ℝ)/(⌈√s⌉₊:ℝ)⌉₊:ℝ)*s ≤ 2*(b:ℝ)^2 := by
      have hm := mul_le_mul hstep hsb (Real.sqrt_nonneg _) (by positivity)
      rw [mul_assoc, Real.mul_self_sqrt hs.le] at hm
      linarith
    change (⌈(b:ℝ)/(⌈√s⌉₊:ℝ)⌉₊:ℝ)*s^2 ≤ _
    have hx := mul_le_mul hsmall (show s ≤ a+(c:ℝ) from hsum) hs.le (by positivity)
    linarith only [hx, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg c)]

/-- Sum arbitrary tile charges satisfying the fixed-coefficient program bound.
No occurrence of the large unpadded side enters the rpow slack. -/
theorem tiling_cost {a c b r : ℕ} {δ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : b^2 ≤ r) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (pay : Fin (tiles a c b) → ℕ)
    (hp : ∀ u, (pay u:ℝ) ≤ C * (tileSide a c b:ℝ)^(2+δ)) :
    ∑ u, (pay u:ℝ) ≤ 2*C*(r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  have hpos : 0 < (tileSide a c b:ℝ) := by unfold tileSide; positivity
  have hside : tileSide a c b ≤ r := le_trans (min_le_right _ _) hr
  calc
    _ ≤ ∑ _u : Fin (tiles a c b), C * (tileSide a c b:ℝ)^(2+δ) :=
      sum_le_sum fun u _ => hp u
    _ = C * (tileSide a c b:ℝ)^δ * ((tiles a c b:ℝ) * (tileSide a c b:ℝ)^2) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_add hpos,
        Real.rpow_two]
      ring
    _ ≤ C * (r:ℝ)^δ * (2 * Cost.shape a c ((b:ℝ)^2)) := by
      apply mul_le_mul _ (tile_area ha hb) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
        (by exact_mod_cast hside) hδ) hC
    _ = _ := by ring

end UMP.Rect
