import UMP.RectCost
import OAI.LinearAlgebra.MatrixExponent.Integral.Model

/-!
# Restriction and change of scalars for the exact integer rank witness

The shape (2,2,1) in the exponent theorem has dimensions (q²,q²,q).
No field sampling, specialization of rational functions, or passage from
a finite-field functional identity to a polynomial identity is needed.
-/

namespace UMP.Rect

open OAI.LinearAlgebra.MatrixExponent

theorem narrow_benchmark : Rectangle.U 2 2 1 = 4 := by
  norm_num [Rectangle.U, Rectangle.benchmark]

private theorem outer_side (q : ℕ) : Integral.side q 2 = q^2 := by
  simp [Integral.side, Rectangle.side, ← Nat.cast_pow]

private theorem inner_side (q : ℕ) : Integral.side q 1 = q := by
  simp [Integral.side, Rectangle.side]

/-- Directly restrict the three legs and interpret every integer coefficient
in the chosen ring. -/
theorem restrict_witness (F : Type) [CommRing F]
    {q i j l k : ℕ} (hi : Integral.side q 2 ≤ i) (hj : Integral.side q 2 ≤ j)
    (hl : Integral.side q 1 ≤ l) (h : Integral.Rank ℤ i j l k) :
    Nonempty (Seed F q k) := by
  rw [outer_side] at hi hj
  rw [inner_side] at hl
  let row : Sq q → Fin i := Fin.castLE hi
  let col : Sq q → Fin j := Fin.castLE hj
  let mid : Fin q → Fin l := Fin.castLE hl
  obtain ⟨a,b,c,hc⟩ := h
  let e := Int.castRingHom F
  refine ⟨⟨fun t x => e (a t (row x.1, mid x.2)),
    fun t y => e (b t (mid y.1, col y.2)),
    fun t r s => e (c t (row r, col s)), ?_⟩⟩
  intro x y r s
  have hmap := congrArg e (hc (row x.1, mid x.2) (mid y.1,col y.2) (row r, col s))
  simpa only [map_sum, map_mul, apply_ite e, map_one, map_zero, row, mid, col, Fin.castLE_inj]
    using hmap

/-- Uniformization uses only one exact integer witness at the fixed shape. -/
theorem uniform_of_witness (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ)
    (hw : ∃ q i j l k : ℕ, 2 ≤ q ∧ Integral.side q 2 ≤ i ∧ Integral.side q 2 ≤ j ∧
      Integral.side q 1 ≤ l ∧ Integral.Rank ℤ i j l k ∧
      (k:ℝ) < (q:ℝ)^(2 * (2 + δ))) : Uniform F δ := by
  obtain ⟨q,i,j,l,k,hq,hi,hj,hl,h,hk⟩ := hw
  obtain ⟨R⟩ := restrict_witness F hi hj hl h
  apply uniform_of_seed R hq hδ
  rw [Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_two] at hk
  exact hk

end UMP.Rect
