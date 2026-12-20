import UMP.WallCertified

/-! # The exponent for the measured events of the concrete algorithm

This sum has five summands. In particular it is not the number of
instructions, and the final packet component does not charge constructing
the sparse transfer tables or simulating array access on the machine.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Augment Reverse Layers PhaseLink.Reduced Real
variable {F : Type} [Field F] {n r : ℕ}
    {A : PairMatrix F r n} {C B δ ε : ℝ}

def recorded (z : (Combined F r n × List Charge) × ℕ) :=
  z.1.1.one.work + z.1.1.events + (z.1.2.map Charge.amount).sum +
    (z.1.2.map Charge.repair).sum + z.2

noncomputable def multiplier (B C δ : ℝ) := C + 12893 + 1665*B*(4:ℝ)^δ

private theorem expand_power (hr : 0 < r) :
    (r:ℝ)^((3:ℝ)/2 + δ) = (r:ℝ) * √(r:ℝ) * (r:ℝ)^δ := by
  have hr0 : 0 < (r:ℝ) := by positivity
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,
    Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one, Real.sqrt_eq_rpow]

set_option maxHeartbeats 800000 in
theorem recorded_le {z : (Combined F r n × List Charge) × ℕ}
    (hr : 0 < r) (hc : 0 < C) (hd : 0 ≤ δ) (m : Measured A B δ z.1)
    (one : (z.1.1.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ)
    (packet : z.2 ≤ 225*(n*r)*r.sqrt) :
    (recorded z:ℝ) ≤ multiplier B C δ * (↑(2*n):ℝ) *
      (r:ℝ)^((3:ℝ)/2 + δ) * Cost.logFactor r := by
  obtain ⟨l,full,_,events,_⟩ := m.one_route
  have e := events.trans (mul_le_mul_of_nonneg_left
    (Cost.searchBudget_bound hr (full.deficit (comparison A))) (by positivity))
  have sw := m.sweep
  have re := m.repair
  unfold allowance at re
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)] at sw re
  have hl := Cost.logFactor_ge_one hr
  have hd' := Real.one_le_rpow (show (1:ℝ) ≤ r by exact_mod_cast hr) hd
  have hl' : 0 ≤ Cost.logFactor r := zero_le_one.trans hl
  have p : (z.2:ℝ) ≤ 225 * ((2:ℝ)*n) * r * √(r:ℝ) := by
    calc
      _ ≤ ↑(225*(n*r)*r.sqrt : ℕ) := by exact_mod_cast packet
      _ ≤ 225 * ((2:ℝ)*n) * r * √(r:ℝ) := by
        push_cast
        rw [← mul_assoc (225:ℝ)]
        gcongr
        · linarith
        · exact Real.nat_sqrt_le_real_sqrt
  have ep := p.trans (le_mul_of_one_le_right (by positivity) hl)
  have first := one.trans (le_mul_of_one_le_right (by positivity) hl)
  have scale := le_mul_of_one_le_right
    (show 0 ≤ (n:ℝ)*r*√(r:ℝ)*Cost.logFactor r by positivity) hd'
  unfold recorded multiplier
  rw [expand_power hr]
  push_cast at first e sw re ⊢
  linarith only [first,e,sw,re,ep,scale]

theorem recorded_absorb (hb : 0 < B) (hc : 0 < C) (hd : 0 ≤ δ) (gap : δ < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r n : ℕ} {A : PairMatrix F r n}
      (z : (Combined F r n × List Charge) × ℕ), 0 < r → Measured A B δ z.1 →
        (z.1.1.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ →
        z.2 ≤ 225*(n*r)*r.sqrt →
        (recorded z:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  have pos : 0 < multiplier B C δ := by unfold multiplier; positivity
  obtain ⟨L,pl,absorb⟩ := Cost.logFactor_absorb 0 (sub_pos.mpr gap)
  refine ⟨multiplier B C δ * L,by positivity,?_⟩
  intro r n A z hr m one packet
  have bound := absorb hr
  rw [zero_add,pow_one] at bound
  refine (recorded_le hr hc hd m one packet).trans
    ((mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_)
  rw [show (3:ℝ)/2 + ε = ((3:ℝ)/2 + δ) + (ε-δ) by ring,
    Real.rpow_add (by positivity : (0:ℝ) < r) ((3:ℝ)/2+δ) (ε-δ)]
  exact le_of_eq (by ring)

end UMP.HI.Face.Stair.Logged.Compact
