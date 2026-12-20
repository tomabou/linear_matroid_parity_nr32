import UMP.UnitSecondRun
import UMP.ThreePanelFinish

/-! # Length three on an actual completed, blocked dictionary -/
namespace UMP.UnitSecond
open HI.Carry Augment Dictionary Dictionary.Three Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n} {B δ : ℝ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q}

theorem opening_result (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (T : Stored.Packed F s Z) (h : Completed A s Z) (b : Blocked A s)
    (eq : Stored.unpack T = fundamental h) :
    Batch.Result A s Z (opening R hq T).1 := by
  rw [opening_eq,Batch.Dense.finish_eq,eq]
  exact Batch.finish_spec h b

theorem run_spec (T : Stored.Packed F s Z) (ad : Admissible A) (h : Completed A s Z)
    (b : Blocked A s) (eq : Stored.unpack T = fundamental h)
    (rate : Rate R hq B δ) (pos : 0 < B) :
    let z := run R hq r n (UnitFirst.encode s Z T)
    let t := (opening R hq T).1
    z.1 = UnitFirst.encode t.chosen t.active t.table ∧
      Batch.Result A s Z t ∧
      ((z.2+100+89*r:ℕ):ℝ) ≤ 100312 * longCost n r B δ := by
  have hr := ad.1
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have hn : 0 < n := by omega
  let a := decode r n (UnitFirst.encode s Z T)
  let v := opening R hq T
  let c := emit v.1.table
  obtain ⟨same,ca⟩ := decode_spec T hn
  have ok := opening_result R hq T h b eq
  obtain ⟨g,_⟩ := ok.2.1
  rw [opening_eq] at g
  have cost : (v.2:ℝ) ≤ 100212 * longCost n r B δ := opening_le R hq T rate pos ad h g
  obtain ⟨out,cc⟩ := emit_spec v.1.table
  have overhead : ((a.2+c.2+104+89*r:ℕ):ℝ) ≤ 100 * longCost n r B δ := by
    apply Batch.Indexed.extra_le pos hr
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have := Nat.le_mul_of_pos_left r hn
    have := Nat.le_mul_of_pos_right n hr
    change a.2 ≤ _ at ca
    change c.2 ≤ _ at cc
    omega
  dsimp only [run]
  rw [same]
  refine ⟨out,ok,?_⟩
  change ((2+a.2+1+v.2+1+c.2+100+89*r:ℕ):ℝ) ≤ _
  rw [show 2+a.2+1+v.2+1+c.2+100+89*r = v.2 + (a.2+c.2+104+89*r) by omega,
    Nat.cast_add, show (100312:ℝ) = 100212 + 100 by norm_num,add_mul]
  exact add_le_add cost overhead

end UMP.UnitSecond
