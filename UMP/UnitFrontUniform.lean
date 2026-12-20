import UMP.UnitFront

/-! # The complete opening sweep as a Code program on every admissible input -/

namespace UMP.UnitCost.Front
open Virtual Augment Dictionary Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n q k : ℕ} {ε C : ℝ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q}

theorem uniform (rate : Rate R hq C ε) (hc : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, ∀ (A : PairMatrix F r n) (ha : Admissible A),
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let t := UnitBatch.Dense.finish p R hq A
      let z := (prepare R hq).run A ()
      Matches t z.1 ∧ UnitBatch.Result A t ∧
        ((z.2 + 20 + t.work : ℕ):ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  obtain ⟨K,hK,h⟩ := UnitOne.uniform rate hc he.le
  refine ⟨K+100,by positivity,?_⟩
  intro r n A ha p t z
  obtain ⟨e,good,amt⟩ := h r n A ha
  obtain ⟨m,c⟩ := prepare_spec (R := R) (hq := hq) A t e
  refine ⟨m,good,?_⟩
  have hr := ha.1
  have dim : r ≤ 2*n := by simpa [ha.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have hn : 1 ≤ n := by omega
  have small : 32 + 89*r + 20 ≤ 50 + n*(31+r*102) := by
    have := Nat.le_mul_of_pos_left (31+r*102) hn
    omega
  have H := Probe.linear_absorb A ha small he
  have step : z.2 + 20 + t.work ≤ ((UnitOne.run R hq A).2 + t.work) + (32 + 89*r + 20) := by
    change z.2 ≤ _ at c
    omega
  refine (Nat.cast_le.mpr step).trans ?_
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add (amt.trans_eq ?_) H
  rw [Nat.mul_comm n 2,Real.rpow_add (by positivity : (0:ℝ) < r),
    show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
  ring

/-- The same deterministic expression gives a maximal feasible selection
and the stronger overlap inequality on all inputs. It solves all inputs
for which the first sweep leaves fewer than two free rows. -/
theorem greedy (F : Type) [Field F] [DecidableEq F] [Fintype F] {ε : ℝ} (he : 0 < ε) :
    ∃ (p : Program F) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ (A : PairMatrix F r n), Admissible A →
      let z := p.run A ()
      let s := selected n z.1
      z.1.size = n ∧ s = (UnitPhase.first A).2 ∧ Layers.Ready A 1 s ∧
      Three.Blocked A s ∧ (∀ t, Independent A t → t.card + (s ∩ t).card ≤ 2*s.card) ∧
      (r < 2*(s.card+1) → Optimal A s) ∧
      (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  obtain ⟨q,k,hq,R,C,hc,rate⟩ := rate_exists F he
  obtain ⟨K,hK,h⟩ := uniform rate hc he
  refine ⟨.pipe (prepare R hq) mask,K,hK,?_⟩
  intro r n A ha
  let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
  let t := UnitBatch.Dense.finish p R hq A
  let z := (prepare R hq).run A ()
  obtain ⟨m,⟨trace,block,⟨complete,_⟩⟩,work⟩ := h r n A ha
  have eq := trace.eq_first
  have ready : Layers.Ready A 1 t.chosen := by
    refine ⟨complete.independent,?_⟩
    rw [show t.chosen = _ from eq]
    exact fun _ g => UnitPhase.blocked A g
  dsimp only [mask,Code.run]
  rw [m.2.2.2.2]
  refine ⟨m.2.2.2.1,eq,ready,block,fun u hu => ?_,complete.independent.saturated,?_⟩
  · simpa using ready.approx hu
  · refine (Nat.cast_le.mpr ?_).trans work
    change z.2 + 5 + 1 ≤ z.2 + 20 + t.work
    omega

end UMP.UnitCost.Front
