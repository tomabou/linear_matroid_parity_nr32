import UMP.UnitRestoreLoop

/-! # Uniform scalar restoration bound across every layer from five onward

All restoration costs come from the same execution as the optimal
selection. The upper bound does not yet include the price of the
searches and the construction of the wall graphs.
-/

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual

private theorem repair_fee {n r : ℕ} {B δ : ℝ} (hr : 0 < r) (pos : 0 < B) :
    allowance n r B δ * (5*√(r:ℝ)*Cost.logFactor r) ≤ 3*Carry.longCost n r B δ := by
  have l := zero_le_one.trans (Cost.logFactor_ge_one hr)
  have small : allowance n r B δ ≤ Carry.perPanel n r B δ := by
    unfold allowance Carry.perPanel
    gcongr
    norm_num
  apply (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 5*√(r:ℝ)*Cost.logFactor r)).trans
  have p : 0 ≤ Carry.perPanel n r B δ * (√(r:ℝ)*Cost.logFactor r) := by
    unfold Carry.perPanel
    positivity
  unfold Carry.longCost
  linarith only [p]

theorem scalarLoop_absorb {B δ ε : ℝ} (hC : 0 < B) (hd : 0 ≤ δ) (lt : δ < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, 0 < r →
      allowance n r (12*B+560) δ * (5*√(r:ℝ)*Cost.logFactor r) +
        13*Carry.longCost n r B δ ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  have pos : 0 < 12*B+560 := by positivity
  obtain ⟨K,hK,total⟩ := Carry.longCost_absorb hC hd lt
  obtain ⟨L,hL,part⟩ := Carry.longCost_absorb pos hd lt
  refine ⟨3*L+13*K,by positivity,?_⟩
  intro n r hr
  have first := (repair_fee (n := n) (δ := δ) hr pos).trans
    (mul_le_mul_of_nonneg_left (part hr) (by norm_num))
  have second := mul_le_mul_of_nonneg_left (total (n := n) hr) (by norm_num : (0:ℝ) ≤ 13)
  exact (add_le_add first second).trans_eq (by ring)

theorem scalarLoop_uniform (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (K : ℝ), 0 < K ∧
    ∀ {n r a f : ℕ} {A : PairMatrix F r n} {s : Selection n} {Z : Finset (Fin r)}
      {T : Stored.Packed F s Z}, Admissible A → ∀ h : Completed A s Z,
        Stored.unpack T = fundamental h → Ready A a s → 2 ≤ a → a+f = longLayer r →
        let z := scalarLoop R hq f a T
        Optimal A z.1.1.1.1.suffixRun.last ∧
          ((z.1.1.1.2.map Charge.repair).sum:ℝ) + z.2 ≤
          K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨q,k,hq,R,C,hC,rate⟩ := rate_exists F (half_pos he)
  obtain ⟨K,hK,total⟩ := scalarLoop_absorb hC (half_pos he).le (half_lt_self he)
  refine ⟨q,k,hq,R,K,hK,?_⟩
  intro n r a f A s Z T ad h good rd lo size z
  obtain ⟨opt,cost⟩ := scalarLoop_repair R hq rate hC (half_pos he).le ad h good rd lo size
  exact ⟨opt,cost.trans (total ad.1)⟩

end UMP.HI.Face.Stair.Logged.Compact
