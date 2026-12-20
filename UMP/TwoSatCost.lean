import UMP.TwoSat

/-! # Clause visits in the propagation scans of the deterministic solver -/

namespace UMP.TwoSat

open Finset
variable {V : Type} [DecidableEq V]

theorem search_count (C : List (Clause V)) (xs : List V) (s : Finset (Lit V)) :
    (search C (pool C).card xs s).2 ≤ xs.length * (pool C).card := by
  induction xs generalizing s with
  | nil => simp [search]
  | cons x xs ih =>
    have h : (attempt C (pool C).card x s).2 ≤ (pool C).card :=
      (flood_spec (pool C).card (s := insert (x,true) s) (card_le_card sdiff_subset)).2.2.2
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add h (ih _)

theorem sweep_count (C : List (Clause V)) :
    (run C).2 ≤ (labels C).length * (pool C).card := search_count C _ _

theorem labels_length (C : List (Clause V)) : (labels C).length ≤ 2*C.length := by
  unfold labels
  apply (List.dedup_sublist _).length_le.trans
  simp [Nat.two_mul]

theorem run_visits (C : List (Clause V)) :
    (run C).2 * C.length ≤ 2*C.length * (2*C.length) * C.length :=
  Nat.mul_le_mul_right _ ((sweep_count C).trans (Nat.mul_le_mul (labels_length C) (pool_length C)))

theorem sweep_count_finite [Fintype V] (C : List (Clause V)) :
    (run C).2 ≤ Fintype.card V * (Fintype.card V * 2) := by
  refine (sweep_count C).trans (Nat.mul_le_mul ?_ ?_)
  · rw [← List.toFinset_card_of_nodup (show (labels C).Nodup from List.nodup_dedup _)]
    exact card_le_univ _
  · simpa [Lit] using card_le_univ (pool C)

theorem solve_none_iff (C : List (Clause V)) :
    solve C = none ↔ ∀ f, ¬Sat C f := by
  have h := solve_spec C
  cases e : solve C with
  | none => exact iff_of_true rfl (by rw [e] at h; exact h)
  | some f =>
    rw [e] at h
    exact iff_of_false (by simp) (fun hs => hs f h)

end UMP.TwoSat
