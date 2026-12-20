import UMP.UnitRestoreBound
import UMP.HIWallPhase

/-! # Restoration charge of one short phase

Scale the coefficient in the existing per-phase estimate to include
actual scalar loops. The rank-dependent denominator and gain term are
unchanged. In particular a nearly empty panel is accounted for once.
-/

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

private theorem rounds_bound {m d g : ℕ} (hr : 0 < r) (le : m ≤ 2*d*g) :
    (↑((m+r.sqrt)/(r.sqrt+1)) : ℝ) ≤ 1+2*d*g/√(r:ℝ) := by
  let k := (m+r.sqrt)/(r.sqrt+1)
  have h : k*(r.sqrt+1) ≤ r.sqrt+1+2*d*g :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have e : (k:ℝ)*((r.sqrt:ℝ)+1) ≤ (r.sqrt:ℝ)+1+2*d*g := by exact_mod_cast h
  have t : √(r:ℝ) ≤ (r.sqrt:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' r).le⟩
  apply le_trans (b := 1+2*(d:ℝ)*g/((r.sqrt:ℝ)+1))
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    change ((k:ℝ)-1)*_ ≤ _
    linarith
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) t)

theorem exchange_allowance (rate : Rate seed hu B δ) (pos : 0 < B) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (T : Stored.Packed F s Z)
    {p : Outcome n r} (ok : Closed h a p) (g : Completed A p.last p.active) :
    ((UnitRestore.exchange seed hu p.last p.active T).2:ℝ) ≤ allowance n r (12*B+560) δ *
      (1+2*(↑(2*a+1:ℕ):ℝ)*p.gains/√(r:ℝ)) := by
  let rs := Panels.Exec.rows s p.last Z p.active
  have cap : rs.length ≤ 2*(2*a+1)*p.gains := by
    obtain ⟨e,_⟩ := ok.1.2
    have c := Fintype.card_congr e
    simp only [Fresh,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] at c
    unfold rs
    rw [Panels.Exec.rows_length,c]
    have dist := ok.2.1
    unfold distance at dist
    nlinarith
  have k := rounds_bound ad.1 cap
  have hv : 1 ≤ (4*(r:ℝ))^δ :=
    Real.one_le_rpow (by have h1 : (1:ℝ) ≤ r := (by exact_mod_cast ad.1); linarith) hd
  have big : 12 * Carry.perPanel n r B δ ≤ allowance n r (12*B+560) δ := by
    unfold Carry.perPanel allowance
    rw [← mul_assoc 12,← mul_assoc 12]
    gcongr
    linarith only [hv]
  have amt := UnitRestore.exchange_le seed hu rate pos ad h g T
  have slots : (UnitRestore.batches s p.last Z p.active:ℝ)+1 ≤
      2*(1+2*(↑(2*a+1:ℕ):ℝ)*p.gains/√(r:ℝ)) := by
    change (↑((rs.length+r.sqrt)/(r.sqrt+1)):ℝ)+1 ≤ _
    linarith only [k,show 0 ≤ 2*(↑(2*a+1:ℕ):ℝ)*p.gains/√(r:ℝ) by positivity]
  refine amt.trans ((mul_le_mul_of_nonneg_left slots
    (by unfold Carry.perPanel; positivity)).trans ?_)
  rw [← mul_assoc, mul_right_comm 6 _ 2,show (6:ℝ)*2 = 12 by norm_num]
  exact mul_le_mul_of_nonneg_right big (by positivity)

end UMP.HI.Face.Stair.Logged.Compact
