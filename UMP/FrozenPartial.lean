import UMP.FrozenPivot
import Mathlib.Tactic.Ring

/-!
# Reverse-order elimination with an arbitrary set of skipped pairs

The reverse-order condition is imposed only on the unmodified chart.
The same condition holds among the retained pivots after eliminating a
subsequence. Eliminating that remainder gives exactly the full Schur
complement, entry by entry.
-/

namespace UMP.Frozen.Pivot

variable {V F : Type*} [Field F] {A : V → V → F} {p q r : Pivot V}
  {ps qs : List (Pivot V)}

theorem Avoids.other_diagonal (h : q.Avoids A p) :
    q.eliminate A p.row p.col = A p.row p.col := by
  unfold Avoids at h
  split at h <;> simp [eliminate,h]

theorem Avoids.commute (h : q.Avoids A p) :
    p.eliminate (q.eliminate A) = q.eliminate (p.eliminate A) := by
  funext i j
  unfold Avoids at h
  split at h <;> simp [eliminate,h] <;> ring

theorem Avoids.earlier (h : q.Avoids A p) (g : q.Avoids A r) (hr : r.Avoids A p) :
    r.Avoids (q.eliminate A) p := by
  cases hq : q.tipRow <;> cases he : r.tipRow <;>
    simp [Avoids, hq, he] at h g hr ⊢ <;> simp [eliminate,h,g,hr]

theorem Reverse.right (h : Reverse A (ps ++ qs)) : Reverse A qs := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact ih h.2.2

theorem Reverse.left_avoided (h : Reverse A (ps ++ q :: qs)) (hr : r ∈ ps) :
    q.Avoids A r := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp hr with hr | hr
    · subst r
      exact h.2.1 q (by simp)
    · exact ih h.2.2 hr

theorem Reverse.remove (h : Reverse A (ps ++ q :: qs)) :
    Reverse (q.eliminate A) (ps ++ qs) := by
  induction ps with
  | nil =>
    change Reverse A (q :: qs) at h
    exact h.2.2.transfer h.2.1
  | cons p ps ih =>
    have hp : q.Avoids A p := h.2.1 q (by simp)
    refine ⟨hp.other_diagonal.trans_ne h.1,?_,ih h.2.2⟩
    intro r hr
    rcases List.mem_append.mp hr with l | l
    · exact hp.earlier (h.2.2.left_avoided l) (h.2.1 r (by simp [l]))
    · exact (h.2.2.right.2.1 r l).preserve (h.2.1 r (by simp [l]))

/-- A late pivot can be delayed past the earlier ones in this sequence.
Each of those pairs has its tip contact to the late pivot equal to zero. -/
theorem Reverse.delay (h : Reverse A (p :: ps)) :
    p.eliminate (run A ps) = run (p.eliminate A) ps := by
  induction ps generalizing A with
  | nil => rfl
  | cons q qs ih =>
    have h' : Reverse (q.eliminate A) (p :: qs) := remove (ps := [p]) (qs := qs) h
    rw [run,run,ih h',(h.2.1 q List.mem_cons_self).commute]

theorem Reverse.filter_after (h : Reverse A (ps ++ qs)) (del : Pivot V → Bool) :
    Reverse (run A (qs.filter del)) (ps ++ qs.filter (fun p => !del p)) := by
  induction qs generalizing A ps with
  | nil => simpa [run] using h
  | cons q qs ih =>
    cases hq : del q
    · have h' : Reverse A ((ps ++ [q]) ++ qs) := by simpa using h
      simpa [hq] using ih h'
    · simpa [hq,run] using ih h.remove

theorem Reverse.remaining (h : Reverse A ps) (del : Pivot V → Bool) :
    Reverse (run A (ps.filter del)) (ps.filter (fun p => !del p)) :=
  filter_after (ps := []) (qs := ps) h del

/-- Full normalization agrees with normalization in two passes. -/
theorem Reverse.split_run (h : Reverse A ps) (del : Pivot V → Bool) :
    run (run A (ps.filter del)) (ps.filter (fun p => !del p)) = run A ps := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    have h' := h.2.2.transfer h.2.1
    cases hp : del p
    · have h'' : Reverse A (p :: ps.filter del) :=
        ⟨h.1,fun q hq => h.2.1 q (List.mem_filter.mp hq).1,h.2.2.filtered del⟩
      simpa [hp,run,h''.delay] using ih h'
    · simpa [hp,run] using ih h'

theorem Reverse.split_nonsingular {n : ℕ} (h : Reverse A ps) (del : Pivot V → Bool)
    (u v : Fin n → V) :
    (block (run A (ps.filter del)) (ps.filter (fun p => !del p)) u v).det ≠ 0 ↔
      (block A ps u v).det ≠ 0 := by
  rw [(h.remaining del).nonsingular_iff, h.nonsingular_iff,h.split_run]

theorem Reverse.filtered_diagonal (h : Reverse A (ps ++ qs)) (del : Pivot V → Bool)
    (hr : r ∈ ps ++ qs.filter (fun p => !del p)) :
    run A (qs.filter del) r.row r.col = A r.row r.col := by
  induction qs generalizing A ps with
  | nil => rfl
  | cons q qs ih =>
    cases hq : del q
    · have h' : Reverse A ((ps ++ [q]) ++ qs) := by simpa using h
      have hr' : r ∈ (ps ++ [q]) ++ qs.filter (fun p => !del p) := by
        simpa [hq,or_assoc] using hr
      simpa [hq] using ih h' hr'
    · have hr' : r ∈ ps ++ qs.filter (fun p => !del p) := by simpa [hq] using hr
      have d : q.eliminate A r.row r.col = A r.row r.col := by
        rcases List.mem_append.mp hr' with l | l
        · exact (h.left_avoided l).other_diagonal
        · exact (h.right.2.1 _ (List.mem_filter.mp l).1).diagonal
      simpa [hq,run,d] using ih h.remove hr'

theorem Reverse.remaining_factors (h : Reverse A ps) (del : Pivot V → Bool) :
    factors (run A (ps.filter del)) (ps.filter (fun p => !del p)) =
      factors A (ps.filter (fun p => !del p)) := by
  unfold factors
  exact congrArg List.prod (List.map_congr_left fun _ hr =>
    filtered_diagonal (ps := []) (qs := ps) h del hr)

/-- The ratio is determined by the deleted pairs' original entries.
This determinant identity includes degenerate old minors. -/
theorem Reverse.split_det {n : ℕ} (h : Reverse A ps) (del : Pivot V → Bool)
    (u v : Fin n → V) :
    (block A ps u v).det = factors A (ps.filter del) *
      (block (run A (ps.filter del)) (ps.filter (fun p => !del p)) u v).det := by
  rw [h.det_block,(h.remaining del).det_block,h.split_run,h.remaining_factors,← mul_assoc]
  congr 1
  have he := ((List.filter_append_perm del ps).map (fun p => A p.row p.col)).prod_eq
  simpa [factors] using he.symm

end UMP.Frozen.Pivot
