import UMP.CostRectRec
import UMP.Rect

/-!
# From scalar evaluation to the rectangular product used by the solver

This file refines the existing work recurrence instead of trusting it as
a primitive. The ceiling logarithm and the two powers used as dimensions
in `Rect.run` are obtained together by `sizeLoop` (`shape`). The type
indices below use the mathematical values of these three outputs.
-/

namespace UMP.Rect.Scalar
open Finset Real
variable {F : Type} [CommRing F] {q k m l : ℕ}

def crop {w : ℕ} (h : m ≤ w) (T : Matrix (Fin w) (Fin w) F) : Built F m m :=
  collect fun i j => .read T (.var (Fin.castLE h i)) (.var (Fin.castLE h j))

theorem crop_steps {w : ℕ} (h : m ≤ w) (T : Matrix (Fin w) (Fin w) F) :
    (crop h T).steps = 2 + m*(5 + m*4) := by
  apply collect_exact (c := 1)
  intro i j
  rfl

private def productAt (R : Seed F q k)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F)
    (n : ℕ) (fit : m ≤ (q^2)^n) (pre : ℕ) : Built F m m :=
  let a := extend ((q^2)^n) (q^n) X
  let b := extend (q^n) ((q^2)^n) Y
  let z := tensor R n a.grid b.grid
  let c := crop fit z.value
  ⟨c.grid, 4+pre+a.steps+b.steps+z.work+c.steps⟩

def multiply (R : Seed F q k) (hq : 2 ≤ q)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) : Built F m m :=
  let d := sizeLoop q m m 0 1 1
  let n := d.1.1
  have fit : m ≤ (q^2)^n := by
    have h := (shape hq m).1
    dsimp only [n,d]
    rw [h]
    exact outer_bound hq m
  productAt R X Y n fit d.2

private theorem padCost {w h : ℕ} (hm : m ≤ w) (hh : h ≤ w) (hw : 1 ≤ w) :
    4+(2+6*m)+(2+w*(5+h*6))+(2+h*(5+w*6))+(2+m*(5+m*4)) ≤ 96*w^2 := by
  have sqw : w ≤ w^2 := by simpa [sq] using Nat.le_mul_of_pos_left w hw
  nlinarith only [hm,hh,hw,sqw,Nat.mul_le_mul_right w hh,Nat.mul_le_mul hm hm]

theorem multiply_spec (R : Seed F q k) (hq : 2 ≤ q)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) :
    (multiply R hq X Y).grid = (Rect.run R hq X Y).value ∧
    (multiply R hq X Y).steps ≤ 2 * (Rect.run R hq X Y).work := by
  have n := (shape hq m).1
  have ne : (sizeLoop q m m 0 1 1).1.1 = Nat.clog (q^2) m := congrArg Prod.fst n
  unfold multiply
  dsimp only
  have eq (i : ℕ) (hi : i = Nat.clog (q^2) m) (fit : m ≤ (q^2)^i) :
      productAt R X Y i fit = productAt R X Y (Nat.clog (q^2) m) (outer_bound hq m) := by
    subst i
    rfl
  rw [eq _ ne]
  dsimp only [productAt]
  let d := Nat.clog (q^2) m
  let w := (q^2)^d
  let h := q^d
  obtain ⟨ax,ac⟩ := extend_spec w h X
  obtain ⟨by',bc⟩ := extend_spec h w Y
  obtain ⟨ez,cz⟩ := tensor_spec R hq d (pad w h X) (pad h w Y)
  obtain ⟨_,ev⟩ := evaluate_spec R d (pad w h X) (pad h w Y)
  have hq' : 0 < q := by omega
  have hh : h ≤ w := Nat.pow_le_pow_left (by nlinarith : q ≤ q^2) d
  have hw : 1 ≤ w := by unfold w; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · change (crop (outer_bound hq m) (tensor R d (extend w h X).grid
      (extend h w Y).grid).value).grid = _
    rw [ax,by',ez]
    rfl
  · rw [crop_steps]
    change 4+(sizeLoop q m m 0 1 1).2+(extend w h X).steps+(extend h w Y).steps+
      (tensor R d (extend w h X).grid (extend h w Y).grid).work+(2+m*(5+m*4)) ≤
      2 * ((evaluate R d (pad w h X) (pad h w Y)).work + 48*w^2)
    rw [ax,by',ev]
    have hsz := (shape hq m).2
    have hoff : m ≤ w := outer_bound hq m
    have hpad := padCost hoff hh hw
    omega

theorem uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ (m l : ℕ), 0 < m → l ≤ ⌈√(m:ℝ)⌉₊ →
      ∀ (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F),
      let z := multiply R hq X Y
      z.grid = X * Y ∧ (z.steps:ℝ) ≤ C * (m:ℝ)^(2+δ) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := Rect.uniform F hδ
  refine ⟨q,k,hq,R,2*C, by positivity, ?_⟩
  intro m l hm hl X Y z
  obtain ⟨hv,hb⟩ := h m l hm hl X Y
  obtain ⟨eq,c⟩ := multiply_spec R hq X Y
  refine ⟨eq.trans hv, (Nat.cast_le.mpr c).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end UMP.Rect.Scalar
