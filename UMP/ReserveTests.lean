import UMP.ReserveOnce
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Number of candidate tests over a whole odd-distance pass

The factor for the number of turns is absent because each head ranges
over the remaining suffix only. Producing the representatives, searching
for pivots and executing an independence test have further costs.
-/

namespace UMP.Reserve
open Layers Candidates
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] {r n a : ℕ}
    {s : Selection n} {A : PairMatrix F r n}

theorem scan_tests (A : PairMatrix F r n) (a : ℕ) (xs : List (Fin n)) (s : Selection n) :
    (scan A a xs s).calls ≤ xs.length.choose (a+1) *
      (width (Fintype.card F) (a+1)).choose (a+2) := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons j js ih =>
    have h : (probe A (atHead A s js.toFinset j a)).2 ≤
        js.length.choose a * (width (Fintype.card F) (a+1)).choose (a+2) := by
      rw [(probe_eq _ _).2]
      exact (tests_le _ _).1.trans ((head_count _ _ _ _ _).trans
        (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (List.toFinset_card_le _))))
    rw [List.length_cons,Nat.choose_succ_succ,Nat.add_mul,scan]
    dsimp only
    split <;> exact Nat.add_le_add h (ih _)

theorem once_tests (A : PairMatrix F r n) (ha : 1 ≤ a) (s : Selection n) :
    (once A a s).calls ≤ s.card.choose a * (width (Fintype.card F) a).choose (a+1) := by
  cases a with
  | zero => omega
  | succ a =>
    simpa only [length_labels,once,Nat.add_sub_cancel,Nat.add_assoc] using scan_tests A a (labels s) s

/-- One length-five phase, even with arbitrarily many successive successes.
Here 2*n is the original number of input columns. -/
theorem five (hA : Admissible A) (hs : Ready A 2 s) :
    Segment A s 3 (once A 2 s).answer ∧
    (once A 2 s).calls ≤ (2*n*r) * (6*(Fintype.card F ^ 4 - 1)).choose 3 := by
  refine ⟨once_spec (by decide) hs,(once_tests A (a := 2) (by decide) s).trans ?_⟩
  have hr : r ≤ 2*n := by
    have h := Matrix.rank_le_card_width A
    rw [hA.2] at h
    simpa [Nat.mul_comm] using h
  have h : s.card ≤ r := by have := hs.1.bound; omega
  have hw : width (Fintype.card F) 2 = 6*(Fintype.card F ^ 4 - 1) := Nat.mul_comm _ _
  rw [hw]
  apply Nat.mul_le_mul_right
  apply (Nat.choose_le_pow _ _).trans
  rw [pow_two]
  exact Nat.mul_le_mul (h.trans hr) h

end UMP.Reserve
