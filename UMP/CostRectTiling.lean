import UMP.CostRectTiles
import UMP.UnitBatchDense

/-! The scalar product above covers the actual tiles, extension, and
assembly operations underlying the panel update. Zero column cases have
no output entries and are dispatched separately by the caller. -/

namespace UMP.Rect.Scalar.Tile
open Real Finset Virtual
variable {F : Type} [CommRing F] {q k a b c : ℕ}

private theorem overhead {x y z s l : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z)
    (hs : 0 < s) (hl : l ≤ s) (h₁ : a ≤ x*s) (h₂ : c ≤ y*s) :
    (2+x*s*(5+z*l*6)) + (2+z*l*(5+y*s*6)) + 2 +
      x*y*z*((2+s*(5+l*8)) + (2+l*(5+s*8)) + 7) +
      (2+a*(5+c*(2+z*7+3))+6*a*c) ≤ 128*x*y*z*s^2 := by
  have hx : 1 ≤ x := Nat.pos_of_mul_pos_right (lt_of_lt_of_le ha h₁)
  have hy : 1 ≤ y := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hc h₂)
  let m := x*y*z*s^2
  have M : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by unfold m; positivity)
  have tx : x*z*s^2 ≤ m := by
    unfold m
    gcongr
    exact Nat.le_mul_of_pos_right _ hy
  have ty : y*z*s^2 ≤ m := by
    unfold m
    gcongr
    exact Nat.le_mul_of_pos_left _ hx
  have xa : x*s*(z*s) ≤ m := by
    rw [show x*s*(z*s)=x*z*s^2 by ring]
    exact tx
  have yb : z*s*(y*s) ≤ m := by
    rw [show z*s*(y*s)=y*z*s^2 by ring]
    exact ty
  have xx := (Nat.le_mul_of_pos_right _ (by positivity : 0 < z*s)).trans xa
  have zz := (Nat.mul_le_mul_left z hl).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < y*s)).trans yb)
  have xv := (Nat.mul_le_mul_left (x*s) (Nat.mul_le_mul_left z hl)).trans xa
  have yv := (Nat.mul_le_mul_right (y*s) (Nat.mul_le_mul_left z hl)).trans yb
  have az : a*c*z ≤ m := by
    calc
      _ ≤ (x*s)*(y*s)*z := Nat.mul_le_mul_right z (Nat.mul_le_mul h₁ h₂)
      _ = _ := by unfold m; ring
  have ac := (Nat.le_mul_of_pos_right _ hz).trans az
  have aa := h₁.trans xx
  have sqs : s ≤ s^2 := by simpa [sq] using Nat.le_mul_of_pos_left s hs
  have hs' : 1 ≤ s^2 := (show 1 ≤ s from hs).trans sqs
  have per : 2+s*(5+l*8) + (2+l*(5+s*8)) + 7 ≤ 37*s^2 := by
    nlinarith only [sqs,hl,hs',Nat.mul_le_mul_left s hl]
  have full : x*y*z*(2+s*(5+l*8) + (2+l*(5+s*8)) + 7) ≤ 37*m :=
    (Nat.mul_le_mul_left (x*y*z) per).trans (by unfold m; exact le_of_eq (by ring))
  rw [show 128*x*y*z*s^2 = 128*m by unfold m; ring]
  linarith only [M,xx,zz,xv,yv,aa,ac,az,full]

variable (p : Plan a c b) (R : Seed F q k) (hq : 2 ≤ q)

/-- No dependence on the ratio of the two outer dimensions. -/
theorem tiled_steps (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    (tiled p R hq X Y).steps ≤ 2 * (p.product R hq X Y).work := by
  let U := pad (p.x*p.s) (p.z*p.l) X
  let V := pad (p.z*p.l) (p.y*p.s) Y
  let t := p.x*p.y*p.z
  let e := (2+p.s*(5+p.l*8)) + (2+p.l*(5+p.s*8)) + 7
  have E :
      (∑ i : Fin t, ((piece p R hq U V (p.index.symm i)).work+7)) ≤
      2*(∑ i : Fin t, (p.piece R hq U V (p.index.symm i)).work) + t*e := by
    rw [mul_sum,show t*e = ∑ _ : Fin t,e by simp [smul_eq_mul], ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := (piece_spec p R hq U V (p.index.symm i)).2
    unfold e
    omega
  have hs : 0 < p.s := by rw [p.side,Rect.tileSide]; positivity
  have hl : p.l ≤ p.s := by
    apply p.narrow.trans
    exact Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, by
      exact_mod_cast (show p.s ≤ p.s^2 by simpa [sq] using Nat.le_mul_of_pos_left p.s hs)⟩)
  have hz : 0 < p.z := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hb p.inner)
  have oh := overhead ha hc hz hs hl p.rows p.cols
  obtain ⟨ea,ca⟩ := extend_spec (p.x*p.s) (p.z*p.l) X
  obtain ⟨eb,cb⟩ := extend_spec (p.z*p.l) (p.y*p.s) Y
  have hr : t*(128*p.s^2) = 128*p.x*p.y*p.z*p.s^2 := by unfold t; ring
  simp only [tiled,(assemble_spec p _).2,vec_get,ea,eb,Plan.product,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold t e U V at E
  unfold t at hr
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at E
  omega

theorem dense_spec {F : Type} [Field F] (R : Seed F q k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    let z := tiled p R hq X Y
    let d := UnitBatch.Dense.product R hq p X Y
    z.grid = d.value ∧ z.grid = X * Y ∧ z.steps ≤ 2*d.work := by
  dsimp only
  rw [UnitBatch.Dense.product_eq]
  exact ⟨tiled_eq p R hq X Y,(tiled_eq p R hq X Y).trans (p.product_eq R hq X Y),
    tiled_steps p R hq ha hb hc X Y⟩

theorem uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), 0 < c → b^2 ≤ r →
        ∀ (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F),
          let z := tiled (plan c ha hb) R hq X Y
          z.grid = X * Y ∧ (z.steps:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := all_products hδ (Rect.uniform F hδ)
  refine ⟨q,k,hq,R,2*C,by positivity,?_⟩
  intro a b c r ha hb hc hr X Y z
  obtain ⟨hv,hs⟩ := h a b c r ha hb hr X Y
  have e := tiled_eq (plan c ha hb) R hq X Y
  have le := tiled_steps (plan c ha hb) R hq ha hb hc X Y
  refine ⟨e.trans hv,(Nat.cast_le.mpr le).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc 2 C, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end UMP.Rect.Scalar.Tile
