import UMP.UnitPrefixUniform

/-! # The residual problem for the unit-cost target

Both short-circuit decisions use scalar dimensions only. A call to
the continuation is restricted to an actual restored dictionary with
at least two selected pairs, two uncovered rows, and no gain of
length below five. No test of optimality or of a rank is performed.
-/
namespace UMP.UnitCost.Prefix
open Virtual Augment Dictionary Dictionary.Three Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n q k : ℕ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q}

def stop : Code F (Front.State F) Bool :=
  let active : Code F (Front.State F) ℕ := .pipe (.pipe .snd .snd) .fst
  let used : Code F (Front.State F) ℕ := .pipe (.both .rows active) .minus
  let four : Code F (Front.State F) ℕ := .pipe (.pipe (.pipe (.pipe .zero .inc) .inc) .inc) .inc
  .branch Front.finished (.bit true) (.pipe (.both used four) .lt)

def resume (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (p : Code F (Front.State F) (Array Bool)) : Program F :=
  .pipe (prepare R hq) (.branch stop Front.mask p)

def Hard (r : ℕ) (x : Front.State F) :=
  2 ≤ x.2.2.1 ∧ 4 ≤ r - x.2.2.1

theorem stop_spec (A : PairMatrix F r n) (x : Front.State F) :
    (stop.run A x).2 ≤ 35 ∧ ((stop.run A x).1 = false ↔ Hard r x) := by
  by_cases h : x.2.2.1 < 2
  · simp [stop,Front.finished,Code.run,h,Hard,not_le.mpr h]
  · simp [stop,Front.finished,Code.run,h,Hard,le_of_not_gt h]

theorem resume_spec (A : PairMatrix F r n) (p : Code F (Front.State F) (Array Bool)) :
    let x := (prepare R hq).run A ()
    let z := (resume R hq p).run A ()
    (Hard r x.1 ∧ z.1 = (p.run A x.1).1 ∧ z.2 ≤ x.2+60+(p.run A x.1).2) ∨
    (¬ Hard r x.1 ∧ z.1 = x.1.2.1.1 ∧ z.2 ≤ x.2+60) := by
  let x := (prepare R hq).run A ()
  obtain ⟨cost,spec⟩ := stop_spec A x.1
  dsimp only [resume,Front.mask,Code.run]
  cases h : (stop.run A x.1).1 with
  | false =>
    left
    refine ⟨spec.mp h,?_⟩
    simp only [
      Bool.false_eq_true,↓reduceIte,true_and]
    unfold x at cost
    omega
  | true =>
    right
    refine ⟨fun e => by have := spec.mpr e; simp [h] at this,?_⟩
    simp only [↓reduceIte,true_and]
    unfold x at cost
    omega

omit [DecidableEq F] in
theorem hard_iff {A : PairMatrix F r n} {v : Batch.Output F r n} {x : Front.State F}
    {s : Selection n} {Z : Finset (Fin r)}
    (m : Matches v x) (h : Batch.Result A s Z v) :
    Hard r x ↔ 2 ≤ v.active.card ∧ 2 ≤ v.chosen.card := by
  obtain ⟨done,_⟩ := h.2.1
  have := done.2
  unfold Hard
  rw [m.2.2.1]
  omega

theorem target_iff :
    Target ↔ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε →
      ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
        (C : ℝ) (p : Code F (Front.State F) (Array Bool)) (K : ℝ),
        0 < C ∧ Rate R hq C (ε/2) ∧ 0 < K ∧
        ∀ (r n : ℕ) (A : PairMatrix F r n) (_ : Admissible A),
          let x := ((prepare R hq).run A ()).1
          Hard r x →
          let z := p.run A x
          z.1.size = n ∧ Optimal A (selected n z.1) ∧
            (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  constructor
  · intro h F _ _ _ ε he
    obtain ⟨q,k,hq,R,C,hc,rate⟩ := rate_exists F (half_pos he)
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
    obtain ⟨m,_,good,bound⟩ := hb r n A ha
    unfold Solves
    dsimp only
    rw [add_mul,add_mul]
    rcases resume_spec (R := R) (hq := hq) A p with
      ⟨hard,out,cost⟩ | ⟨done,out,cost⟩
    · obtain ⟨sz,opt,c⟩ := hp r n A ha hard
      rw [out]
      refine ⟨sz,opt,?_⟩
      have b := Nat.cast_le (α := ℝ) |>.mpr cost
      rw [Nat.cast_add] at b
      exact b.trans (add_le_add bound c)
    · obtain ⟨sz,_,_,opt⟩ := quality (t := t) m good
      rw [out]
      refine ⟨sz,opt ?_,((Nat.cast_le.mpr cost).trans bound).trans
        (le_add_of_nonneg_right (by positivity))⟩
      have rest := mt (hard_iff m good).mpr done
      rw [m.2.2.1,m.2.2.2.2]
      by_cases ha' : x.1.2.2.1 < 2
      · exact .inl (m.2.2.1 ▸ ha')
      · exact .inr (.inl (lt_of_not_ge (fun huge =>
          rest ⟨m.2.2.1 ▸ le_of_not_gt ha',huge⟩)))

end UMP.UnitCost.Prefix
