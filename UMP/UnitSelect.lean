import UMP.UnitProbe

/-! # Selecting and writing one independent pair

The program emits n bits, including when all candidates fail. It solves
every instance of optimum at most one. No rank or independence oracle is
used to decide whether a pair is accepted.
-/
namespace UMP.UnitCost.Probe
open Code Finset

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

/-- First success or the exclusive bound n. -/
def pick : Code F Unit ℕ := .find .pairs (.pipe .snd test)

def emit : Code F ℕ (Array Bool) := .tab .pairs (.pipe .arg .eq)

def one : Program F := .pipe pick emit

theorem pick_le (A : PairMatrix F r n) :
    (pick.run A ()).2 ≤ 3 + n*(25 + r*102) := by
  have h := find_le A .pairs (.pipe .snd test) () (22 + r*102) (by
    intro i
    simp only [Code.run]
    have := test_le A i
    omega)
  exact (h.trans (by change 1 + 2 + n * (22 + r * 102 + 3) ≤ 3 + n * (25 + r * 102)
                     rw [show 22 + r*102 + 3 = 25 + r*102 by omega]))

theorem pick_spec (A : PairMatrix F r n) :
    let j := (pick.run A ()).1
    (∃ i : Fin n, j = i.val ∧ Independent A {i}) ∨
    (j = n ∧ ∀ i : Fin n, ¬ Independent A {i}) := by
  let j := (pick.run A ()).1
  have h : (j < n ∧ (test.run A j).1 = true) ∨
      (j = n ∧ ∀ i < n, (test.run A i).1 ≠ true) :=
    find_spec A .pairs (.pipe .snd test) ()
  rcases h with ⟨hj,ok⟩|⟨hj,fail⟩
  · exact .inl ⟨⟨j,hj⟩,rfl,(test_spec A ⟨j,hj⟩).mp ok⟩
  · exact .inr ⟨hj,fun i e => fail i i.isLt ((test_spec A i).mpr e)⟩

theorem emit_spec (A : PairMatrix F r n) (j : ℕ) :
    let z := emit.run A j
    z.1.size = n ∧ (∀ i : Fin n, i ∈ selected n z.1 ↔ j = i.val) ∧
    z.2 = 3 + n*6 := by
  simp [emit,Code.run,build,selected]
  exact ⟨fun _ => ⟨of_decide_eq_true,decide_eq_true⟩,by omega⟩

theorem output (A : PairMatrix F r n) :
    let z := one.run A ()
    z.1.size = n ∧ (z.2 ≤ 7 + n * (31 + r*102)) ∧
    ((∃ i, selected n z.1 = {i} ∧ Independent A {i}) ∨
      (selected n z.1 = ∅ ∧ Optimal A ∅)) := by
  let j := (pick.run A ()).1
  obtain ⟨size,mem,cost⟩ := emit_spec A j
  refine ⟨size,?_,?_⟩
  · change (pick.run A ()).2 + (emit.run A j).2 + 1 ≤ _
    have h := pick_le A
    rw [cost]
    rw [Nat.mul_add] at h ⊢
    omega
  · change (∃ i, selected n (emit.run A j).1 = {i} ∧ Independent A {i}) ∨ _
    rcases pick_spec A with ⟨i,hi,ok⟩ | ⟨hj,fail⟩
    · left
      refine ⟨i,?_,ok⟩
      change j = i.val at hi
      ext t
      rw [mem,hi,Fin.val_inj,eq_comm,mem_singleton]
    · right
      refine ⟨?_,optimal_empty fail⟩
      change j = n at hj
      change selected n (emit.run A j).1 = ∅
      ext t
      rw [mem,hj]
      simp [ne_of_gt t.isLt]

theorem one_optimal (A : PairMatrix F r n)
    (bound : ∀ s, Independent A s → s.card ≤ 1) :
    Optimal A (selected n (one.run A ()).1) := by
  rcases (output A).2.2 with ⟨i,hi,ok⟩|⟨e,ok⟩
  · rw [hi]
    exact ⟨ok,fun t ht => by simpa using bound t ht⟩
  · rw [e]
    exact ok

omit [DecidableEq F] in
theorem linear_absorb {w : ℕ} (A : PairMatrix F r n) (ha : Admissible A)
    (h : w ≤ 50 + n * (31 + r*102)) {ε : ℝ} (he : 0 < ε) :
    (w:ℝ) ≤ 100 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  have dim : r ≤ 2*n := by simpa [ha.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have hr := ha.1
  have hn : 1 ≤ n := by omega
  have lin : w ≤ 100*(2*n)*r := by
    have hnr : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
    nlinarith
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  calc
    (w:ℝ) ≤ 100 * (↑(2*n):ℝ) * r := by exact_mod_cast lin
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.self_le_rpow_of_one_le one (by linarith)

/-- The same fixed program is optimal on all instances with ν ≤ 1,
including every instance with fewer than four rows. -/
theorem solves_one (A : PairMatrix F r n) (ha : Admissible A) {ε : ℝ} (he : 0 < ε)
    (bound : ∀ s, Independent A s → s.card ≤ 1) :
    Solves one A 100 ε := by
  obtain ⟨size,cost,_⟩ := output A
  exact ⟨size,one_optimal A bound,linear_absorb A ha (by omega) he⟩

end UMP.UnitCost.Probe
