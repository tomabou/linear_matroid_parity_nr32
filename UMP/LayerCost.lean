import UMP.Layered

/-!
# A lower bound on the numerical tests performed by the layer enumerator

Record only the calls at the *start* of a pass. Each such call is the
first step of the actual Batch.loop. All later calls can only increase
the work. In particular an optimal starting selection need not make the
search cheap.
-/

namespace UMP.Layers
open Batch Candidates Finset
open scoped symmDiff

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
    {A : PairMatrix F r n} {s : Selection n} {a k f : ℕ}

def firstTests (A : PairMatrix F r n) (s : Selection n) (a : ℕ) :=
  tests A (restricted (s ∆ s) s a)

/-- The same pair as walk, with the number of first-call tests attached. -/
def counted (A : PairMatrix F r n) :
    ℕ → ℕ → Selection n → (List (Selection n) × Selection n) × ℕ
  | 0, _, s => (([],s),0)
  | f+1, a, s =>
    if skip r a s then (([],s),0)
    else
      let z := pass r (seek A) a s
      let y := counted A f (a+1) z.2
      ((z.1 ++ y.1.1, y.1.2), firstTests A s a + y.2)

theorem counted_eq (A : PairMatrix F r n) (f a : ℕ) (s : Selection n) :
    (counted A f a s).1 = walk r (seek A) f a s := by
  induction f generalizing a s with
  | zero => rfl
  | succ f ih =>
    rw [counted, walk]
    split
    · rfl
    · dsimp only
      rw [ih]

theorem no_success (ho : Optimal A s) (a : ℕ) : seek A s s (2*a+1) = none := by
  have h := seek_exact A s s (2*a+1)
  cases e : seek A s s (2*a+1) with
  | none => rfl
  | some t =>
    rw [e] at h
    exact ((optimal_iff_no_gain ho.1).mp ho ⟨t,h.2.2⟩).elim

theorem unchanged (ho : Optimal A s) (a : ℕ) : pass r (seek A) a s = ([],s) := by
  rw [pass, loop, no_success ho]

theorem spent (ho : Optimal A s) (a : ℕ) :
    firstTests A s a = s.card.choose a * (n-s.card).choose (a+1) := by
  have hh := (scheduled_tests A s s a).2 (no_success ho a)
  simpa [firstTests, card_compl] using hh

theorem reached (ho : Optimal A s) (hk : s.card = k)
    (hn : 2*k+1 ≤ n) (hr : 2*k+2 ≤ r)
    (ha : a ≤ k) (hf : k < a+f) :
    (n-k).choose (k+1) ≤ (counted A f a s).2 := by
  induction f generalizing a with
  | zero => omega
  | succ f ih =>
    have hskip : skip r a s ≠ true := by
      intro e
      simp only [skip,decide_eq_true_eq] at e
      omega
    rw [counted, ite_eq_right hskip]
    dsimp only
    rw [unchanged ho]
    by_cases e : a = k
    · rw [spent ho, hk, e, Nat.choose_self, one_mul]
      exact Nat.le_add_right _ _
    · exact (ih (a := a+1) (by omega) (by omega)).trans (Nat.le_add_left _ _)

theorem central (k : ℕ) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*k.succ = 2*k+1+1 by omega, Nat.choose_succ_succ',
      Nat.choose_symm_half, pow_succ]
    have h : 2^k ≤ (2*k+1).choose k := ih.trans (Nat.choose_le_choose k (Nat.le_succ (2*k)))
    omega

theorem expensive {A : PairMatrix F (4*k) (3*k)} {s : Selection (3*k)}
    (ho : Optimal A s) (hc : s.card = k) (hk : 2 ≤ k) :
    2^(k-1) ≤ (counted A (4*k/2-Layered.cutoff (4*k)) (Layered.cutoff (4*k)) s).2 := by
  have hs : (4*k).sqrt ≤ 2*k := by
    have := Nat.sqrt_le' (4*k)
    by_contra! h
    nlinarith
  have ha : Layered.cutoff (4*k) ≤ k := by unfold Layered.cutoff; omega
  have h := reached ho hc (by omega) (by omega) ha
    (f := 4*k/2-Layered.cutoff (4*k)) (by omega)
  apply le_trans _ h
  rw [Nat.choose_symm_of_eq_add (show 3*k-k = (k+1)+(k-1) by omega)]
  exact (central (k-1)).trans (Nat.choose_le_choose _ (by omega))

end UMP.Layers
