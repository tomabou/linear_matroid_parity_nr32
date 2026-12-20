import UMP.UnitPrefix

/-! # Fixed tensor, scalar cost, and output quality for the two sweeps -/
namespace UMP.UnitCost.Prefix
open Virtual Augment Dictionary Dictionary.Three Root.UnitStep.Stack HI.Carry
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q} {B ε : ℝ}

/-- The same seed is used by the greedy phase, the search panels and
the restored dictionary. The additive reserve pays the subsequent guard. -/
theorem uniform (rate : Rate R hq B (ε/2)) (pos : 0 < B) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, ∀ (A : PairMatrix F r n) (ad : Admissible A),
      let p := plan (n*2) ad.1 (show 0 < rootUp r from Nat.succ_pos _)
      let t := UnitBatch.Dense.finish p R hq A
      let v := (opening R hq t.table).1
      let z := (prepare R hq).run A ()
      Matches v z.1 ∧ UnitBatch.Result A t ∧ Batch.Result A t.chosen t.active v ∧
        ((z.2+60:ℕ):ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  have h := half_pos he
  obtain ⟨C,hC,one⟩ := UnitOne.uniform rate pos h.le
  obtain ⟨L,hL,tail⟩ := longCost_absorb pos h.le (half_lt_self he)
  refine ⟨C+100312*L,by positivity,?_⟩
  intro r n A ad p t v z
  obtain ⟨e,good,cost⟩ := one r n A ad
  obtain ⟨m,s,bound⟩ := prepare_spec A ad t good e rate pos
  refine ⟨m,good,s,bound.trans ?_⟩
  rw [add_mul,add_mul]
  refine add_le_add ?_ ?_
  · have hr := ad.1
    have base : (1:ℝ) ≤ r := by exact_mod_cast hr
    refine (Nat.cast_le.mpr (Nat.le_add_right _ t.work)).trans (cost.trans ?_)
    calc
      _ = C * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε/2) := by
        rw [Nat.mul_comm n 2,Real.rpow_add (by positivity : (0:ℝ) < r),
          show (3:ℝ)/2 = 1+1/2 by norm_num,
          Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le base (by linarith)) (by positivity)
  · rw [mul_assoc (100312:ℝ) L, mul_assoc (100312:ℝ)]
    exact mul_le_mul_of_nonneg_left (tail ad.1) (by norm_num)

omit [DecidableEq F] in
theorem quality {A : PairMatrix F r n} {t : UnitBatch.Output F r n}
    {v : Batch.Output F r n} {x : Front.State F}
    (m : Matches v x) (h : Batch.Result A t.chosen t.active v) :
    let s := selected n x.2.1.1
    x.2.1.1.size = n ∧ Layers.Ready A 2 s ∧
    (∀ u, Independent A u → 2*u.card + (s ∩ u).card ≤ 3*s.card) ∧
    (x.2.2.1 < 2 ∨ s.card < 2 ∨ (∀ u, Independent A u → u.card ≤ 2) → Optimal A s) := by
  obtain ⟨l,seg,_,_⟩ := h.1
  obtain ⟨done,_⟩ := h.2.1
  have ready : Layers.Ready A 2 v.chosen := seg.ready
  dsimp only
  rw [m.2.2.2.2]
  refine ⟨m.2.2.2.1,ready,fun u hu => ready.approx hu,?_⟩
  rintro (active|small|limit)
  · rw [m.2.2.1] at active
    exact done.independent.saturated (by have := done.2; omega)
  · refine ⟨ready.1,fun u hu => ?_⟩
    have := ready.approx hu
    omega
  · refine ⟨ready.1,fun u hu => ?_⟩
    have := ready.approx hu
    have := limit u hu
    omega

/-- Unconditional Code program for the first two lengths, including
infeasible trials, empty pivot lists and the last partial product. -/
theorem solve_two (F : Type) [Field F] [DecidableEq F]
    {ε : ℝ} (he : 0 < ε) :
    ∃ (p : Program F) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ (A : PairMatrix F r n), Admissible A →
      let z := p.run A ()
      let s := selected n z.1
      z.1.size = n ∧ Layers.Ready A 2 s ∧
      (∀ u, Independent A u → 2*u.card + (s ∩ u).card ≤ 3*s.card) ∧
      (r < 2*(s.card+1) ∨ (∀ u, Independent A u → u.card ≤ 2) → Optimal A s) ∧
      (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  obtain ⟨q,k,hq,R,B,pos,rate⟩ := rate_exists F (half_pos he)
  obtain ⟨K,hK,h⟩ := uniform rate pos he
  refine ⟨.pipe (prepare R hq) Front.mask,K,hK,?_⟩
  intro r n A ad
  let p := plan (n*2) ad.1 (show 0 < rootUp r from Nat.succ_pos _)
  let t := UnitBatch.Dense.finish p R hq A
  let z := (prepare R hq).run A ()
  obtain ⟨m,_,good,work⟩ := h r n A ad
  obtain ⟨sz,ready,approx,opt⟩ := quality (t := t) m good
  dsimp only [Front.mask,Code.run]
  refine ⟨sz,ready,approx,?_,(Nat.cast_le.mpr ?_).trans work⟩
  · exact fun c => c.elim ready.1.saturated (fun small => opt (.inr (.inr small)))
  · change z.2 + 5 + 1 ≤ z.2 + 60
    omega

end UMP.UnitCost.Prefix
