import UMP.HIOnlineLong
import UMP.HIWallRestore

/-! # Panel count of a long suffix

The work of restoring the dictionary depends on the distance of every
successful search. A failed search contributes no panel. The bound uses
the distances of the actual route, not just an upper bound on its length.
-/
namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Meter.Augmented Finset Real Root.UnitStep.Stack
variable {F : Type} [Field F] {n r : ℕ} {s t : UMP.Selection n}
    {Z W : Finset (Fin r)} {A : PairMatrix F r n} {B δ ε : ℝ}

def roundsAt (r d : ℕ) := (d+1+r.sqrt)/(r.sqrt+1)

def panelVolume (r : ℕ) (s : UMP.Selection n) : List (UMP.Selection n) → ℕ
  | [] => 0
  | t :: l => roundsAt r (distance s t) + panelVolume r t l

theorem roundsAt_spec (h : Completed A s Z) (g : Completed A t W)
    (hw : W ⊆ Z) (gain : Gain A s t) :
    ((Panels.Exec.rows s t Z W).length+r.sqrt)/(r.sqrt+1) = roundsAt r (distance s t) := by
  have one := gain.2
  have removed : (Z \ W).card = 2 := by
    rw [card_sdiff_of_subset hw]
    have := h.2
    have := g.2
    omega
  rw [Panels.Exec.rows_length,(Dictionary.sound h ((pivot_iff h).mpr ⟨hw,g⟩) removed).2]
  rfl

private theorem panelVolume_mul (s : UMP.Selection n) (l : List (UMP.Selection n))
    (len : l.length ≤ r) :
    panelVolume r s l * (r.sqrt+1) ≤ l.length * (r.sqrt+1) + ∑ q ∈ Icc 1 r, lengths s l q := by
  induction l generalizing s with
  | nil => simp [panelVolume]
  | cons t l ih =>
    rw [List.length_cons] at len
    have idx : l.length+1 ∈ Icc 1 r := mem_Icc.mpr ⟨by omega,len⟩
    have split (q : ℕ) : lengths s (t :: l) q =
        (if q = l.length+1 then distance s t else 0) + lengths t l q := by
      rw [lengths]
      split
      · next e => rw [lengths_outside t l q (by omega),Nat.add_zero]
      · rw [Nat.zero_add]
    simp_rw [split]
    rw [panelVolume,Nat.add_mul,List.length_cons,Nat.succ_mul,sum_add_distrib,
      Finset.sum_ite_eq',ite_eq_left idx]
    have one : roundsAt r (distance s t) * (r.sqrt+1) ≤ distance s t+1+r.sqrt :=
      Nat.div_mul_le_self _ _
    have tail := ih t (by omega)
    omega

theorem panelVolume_bound {l : List (UMP.Selection n)} (hr : 0 < r)
    (path : Route A s l t) (rd : Ready A (longLayer r) s) :
    (panelVolume r s l : ℝ) ≤ 2 * √(r:ℝ) * Cost.logFactor r := by
  have len := (path.long_count rd (longLayer_large r)).2
  have realLen : (l.length : ℝ) ≤ √(r:ℝ) :=
    (Nat.cast_le.mpr len).trans Real.nat_sqrt_le_real_sqrt
  have root : √(r:ℝ) ≤ (r.sqrt:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' r).le⟩
  have raw := panelVolume_mul s l (len.trans (Nat.sqrt_le_self _))
  have bill : (panelVolume r s l : ℝ) * (r.sqrt+1:ℝ) ≤
      (l.length:ℝ) * (r.sqrt+1:ℝ) + ∑ q ∈ Icc 1 r, (lengths s l q:ℝ) := by
    exact_mod_cast raw
  have work : (∑ q ∈ Icc 1 r, (lengths s l q:ℝ)) ≤ (r:ℝ) * Cost.logFactor r := path.weighted
  have stretch := le_mul_of_one_le_right (Real.sqrt_nonneg (r:ℝ)) (Cost.logFactor_ge_one hr)
  have hlog := zero_le_one.trans (Cost.logFactor_ge_one hr)
  have hsq : (r:ℝ) * Cost.logFactor r ≤
      √(r:ℝ) * Cost.logFactor r * (r.sqrt+1:ℝ) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.mul_self_sqrt (by positivity : 0 ≤ (r:ℝ))).symm.le.trans
        (mul_le_mul_of_nonneg_left root (by positivity))) hlog
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (r.sqrt:ℝ)+1)
  exact bill.trans ((add_le_add (mul_le_mul_of_nonneg_right (realLen.trans stretch)
    (by positivity)) (work.trans hsq)).trans_eq (by ring))

/-- Per-panel envelope. The 400 term covers the additional mask scans per
successful call, even for a single partially filled panel. -/
noncomputable def perPanel (n r : ℕ) (B δ : ℝ) : ℝ :=
  (416+9*B*(4*(r:ℝ))^δ)*(2*n)*r

noncomputable def longCost (n r : ℕ) (B δ : ℝ) : ℝ :=
  perPanel n r B δ * (2 * √(r:ℝ) * Cost.logFactor r)

theorem longCost_absorb (pos : 0 < B) (d : 0 ≤ δ) (lt : δ < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, 0 < r →
      longCost n r B δ ≤ K * (↑(2*n) : ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  obtain ⟨L,pl,absorb⟩ := Cost.logFactor_absorb 0 (sub_pos.mpr lt)
  refine ⟨2*(416+9*B*(4:ℝ)^δ)*L,by positivity,?_⟩
  intro n r hr
  have hl := absorb hr
  rw [zero_add,pow_one] at hl
  have hr0 : 0 < (r:ℝ) := by positivity
  have hd := Real.one_le_rpow (show (1:ℝ) ≤ r by exact_mod_cast hr) d
  have hcoeff : 416+9*B*(4*(r:ℝ))^δ ≤ (416+9*B*(4:ℝ)^δ)*(r:ℝ)^δ := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]
    linarith only [hd]
  have hlog := zero_le_one.trans (Cost.logFactor_ge_one hr)
  unfold longCost perPanel
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [show (3:ℝ)/2 + ε = 1 + 1/2 + δ + (ε-δ) by ring,
    Real.rpow_add hr0,Real.rpow_add hr0,Real.rpow_add hr0,Real.rpow_one,Real.sqrt_eq_rpow]
  push_cast
  ring

end UMP.HI.Carry
