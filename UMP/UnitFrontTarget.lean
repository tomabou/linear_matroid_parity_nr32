import UMP.UnitFrontUniform

/-! # Seam between the charged greedy sweep and the remaining search -/
namespace UMP.UnitCost.Front
open Virtual Augment Dictionary Root.UnitStep.Stack

/-- The remaining program gets the actual four-array dictionary and both
row maps. It is only run when at least two singleton rows are still live.
The forward direction shows this restriction loses no uniform solutions. -/
theorem target_iff_after_first :
    Target ↔ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε →
      ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
        (C : ℝ) (p : Code F (State F) (Array Bool)) (K : ℝ),
        0 < C ∧ Rate R hq C ε ∧ 0 < K ∧
        ∀ (r n : ℕ) (A : PairMatrix F r n) (_ : Admissible A),
          let x := ((prepare R hq).run A ()).1
          2 ≤ x.2.2.1 →
          let z := p.run A x
          z.1.size = n ∧ Optimal A (selected n z.1) ∧
            (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  constructor
  · intro h F _ _ _ ε he
    obtain ⟨q,k,hq,R,C,hc,rate⟩ := rate_exists F he
    obtain ⟨p,K,hK,hp⟩ := h F ε he
    refine ⟨q,k,hq,R,C,.pipe .fst p,K+100,hc,rate,by positivity,?_⟩
    intro r n A ha x _
    obtain ⟨sz,good,cost⟩ := hp r n A ha
    have extra := Probe.linear_absorb A ha (w := 2) (by omega) he
    dsimp only [Code.run]
    refine ⟨sz,good,?_⟩
    change (↑(1 + (p.run A ()).2 + 1 : ℕ):ℝ) ≤ _
    rw [show 1 + (p.run A ()).2 + 1 = (p.run A ()).2 + 2 by omega,
        Nat.cast_add,add_mul,add_mul]
    exact add_le_add cost extra
  · intro h F _ _ _ ε he
    obtain ⟨q,k,hq,R,C,p,K,hc,rate,hK,hp⟩ := h F ε he
    obtain ⟨B,hB,hb⟩ := uniform rate hc he
    refine ⟨resume R hq p,B+K,by positivity,?_⟩
    intro r n A ha
    let d := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
    let t := UnitBatch.Dense.finish d R hq A
    let x := (prepare R hq).run A ()
    obtain ⟨⟨_,_,count,sz,mem⟩,⟨_,_,⟨complete,_⟩⟩,bound⟩ := hb r n A ha
    have b : (↑(x.2+20:ℕ):ℝ) ≤ B*(↑(2*n):ℝ)*(r:ℝ)^((3:ℝ)/2+ε) :=
      (Nat.cast_le.mpr (Nat.le_add_right _ t.work)).trans bound
    unfold Solves
    rw [resume_eq]
    dsimp only
    rw [add_mul,add_mul]
    by_cases done : x.1.2.2.1 < 2
    · rw [ite_eq_left done]
      dsimp only
      rw [mem]
      refine ⟨sz,complete.independent.saturated ?_,b.trans (le_add_of_nonneg_right (by positivity))⟩
      have rows : 2*t.chosen.card + t.active.card = r := complete.2
      change x.1.2.2.1 = t.active.card at count
      change r < 2*(t.chosen.card+1)
      omega
    · rw [ite_eq_right done]
      obtain ⟨size,opt,cost⟩ := hp r n A ha (Nat.le_of_not_gt done)
      refine ⟨size,opt,?_⟩
      have c := add_le_add b cost
      rw [← Nat.cast_add] at c
      refine (Nat.cast_le.mpr ?_).trans c
      change x.2 + (13+(p.run A x.1).2+1)+1 ≤ x.2 + 20 + (p.run A x.1).2
      omega

end UMP.UnitCost.Front
