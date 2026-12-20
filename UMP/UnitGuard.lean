import UMP.UnitSelect

/-! # Uniform reduction to the remaining positive instances

The prelude is itself a scalar program. It cannot ask for the optimum or
the rank. It skips the continuation exactly when there are at most three
rows or none of the singleton candidates passes the test.
-/
namespace UMP.UnitCost
open Code Probe

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def finishNow : Code F (Unit × ℕ) Bool :=
  .branch (.pipe (.both .snd .pairs) .eq) (.bit true)
    (.pipe (.both .rows (.pipe (.pipe (.pipe (.pipe .zero .inc) .inc) .inc) .inc)) .lt)

def withPrelude (p : Program F) : Program F :=
  .pipe (.both .arg pick) (.branch finishNow (.pipe .snd emit) (.pipe .fst p))

def Hard (A : PairMatrix F r n) : Prop :=
  4 ≤ r ∧ ∃ i : Fin n, Independent A {i}

theorem finish_spec (A : PairMatrix F r n) :
    let j := (pick.run A ()).1
    (finishNow.run A ((),j)).2 ≤ 20 ∧
    ((finishNow.run A ((),j)).1 = false ↔ Hard A) := by
  intro j
  rcases pick_spec A with ⟨i,h,hi⟩|⟨h,bad⟩
  · change j = i.val at h
    rw [h]
    simp [finishNow,Code.run,ne_of_lt i.isLt,Hard,show ∃ i, Independent A {i} from ⟨i,hi⟩]
  · change j = n at h
    rw [h]
    simp [finishNow,Code.run,Hard,bad]

theorem prelude_spec (A : PairMatrix F r n) (p : Program F) :
    let z := (withPrelude p).run A ()
    let b := 50 + n * (31 + r*102)
    (Hard A ∧ z.1 = (p.run A ()).1 ∧ z.2 ≤ b + (p.run A ()).2) ∨
    (¬Hard A ∧ z.1 = (Probe.one.run A ()).1 ∧ z.2 ≤ b) := by
  let j := (pick.run A ()).1
  let a := finishNow.run A ((),j)
  have hc := pick_le A
  rw [Nat.mul_add] at hc
  have ha : a.2 ≤ 20 := (finish_spec A).1
  have ok : a.1 = false ↔ Hard A := (finish_spec A).2
  let e := emit.run A j
  have ht : e.2 = 3 + n*6 := (emit_spec A j).2.2
  let out := if a.1 then (e.1,1+e.2+1) else ((p.run A ()).1,1+(p.run A ()).2+1)
  intro z b
  have data : z = (out.1,1+(pick.run A ()).2+1+(a.2+out.2+1)+1) := by
    simp only [z,withPrelude,Code.run,out,a,e,j]
    rfl
  rw [data]
  unfold b
  rw [Nat.mul_add]
  cases hb : a.1 with
  | false =>
    left
    refine ⟨ok.mp hb,?_,?_⟩ <;> simp only [out,hb,Bool.false_eq_true,↓reduceIte]
    omega
  | true =>
    right
    refine ⟨fun h => by have := ok.mpr h; simp [hb] at this,?_,?_⟩
    · change out.1 = e.1
      simp [out,hb]
    · simp only [out,hb,↓reduceIte]
      omega

theorem early_correct (A : PairMatrix F r n) (h : ¬ Hard A) :
    Optimal A (selected n (Probe.one.run A ()).1) := by
  rcases (output A).2.2 with ⟨i,hi,ok⟩|⟨e,ok⟩
  · rw [hi]
    exact optimal_singleton (by by_contra! g; exact h ⟨g, i, ok⟩) ok
  · rw [e]
    exact ok

/-- This is an exact restriction of the unit-cost target. The continuation
is not charged on an early exit. -/
theorem target_iff :
    Target ↔ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε →
      ∃ (p : Program F) (K : ℝ), 0 < K ∧
        ∀ (r n : ℕ) (A : PairMatrix F r n), Admissible A → Hard A → Solves p A K ε := by
  constructor
  · intro h F _ _ _ ε he
    obtain ⟨p,K,hK,hp⟩ := h F ε he
    exact ⟨p,K,hK,fun r n A ad _ => hp r n A ad⟩
  · intro h F _ _ _ ε he
    obtain ⟨p,K,hK,hp⟩ := h F ε he
    refine ⟨withPrelude p,100+K,by positivity,?_⟩
    intro r n A ad
    have bound := linear_absorb A ad (w := 50 + n * (31 + r*102)) le_rfl he
    unfold Solves
    dsimp only
    rw [add_mul,add_mul]
    rcases prelude_spec A p with ⟨hard,hout,hcost⟩|⟨early,hout,hcost⟩
    · obtain ⟨size,opt,cost⟩ := hp r n A ad hard
      rw [hout]
      refine ⟨size,opt,?_⟩
      have g := Nat.cast_le (α := ℝ) |>.mpr hcost
      rw [Nat.cast_add] at g
      exact g.trans (add_le_add bound cost)
    · rw [hout]
      exact ⟨(output A).1,early_correct A early,
        (linear_absorb A ad hcost he).trans (le_add_of_nonneg_right (by positivity))⟩

end UMP.UnitCost
