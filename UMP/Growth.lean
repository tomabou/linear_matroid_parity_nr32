import UMP.Projection
import UMP.AugmentCompare
import UMP.Metric
import UMP.Reference

/-!
# Unconditional comparison for the original pair matrix

All five results below apply over arbitrary fields without a full-rank
assumption. Only the executable reference loop needs finite enumeration.
-/

namespace UMP

open scoped symmDiff
variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
variable {s t u : Selection n}

theorem comparison (A : PairMatrix F r n) : Comparison A := by
  intro s t u hs ht hu hc
  obtain ⟨B,hbs,hbu,hspan,hlift⟩ := project_comparison hs hu hc
  refine Augment.comparison_bound hbs hbu hc hspan ?_
  intro v hv
  exact ht.2 v ⟨hlift v hv.1, hv.2⟩

theorem gap (hs : Independent A s) (ht : Shortest A s t) (hu : Optimal A u) :
    (u.card - s.card) * (distance s t + 1) ≤ r :=
  (comparison A).deficit hs ht hu.1 (hu.2 _ hs)

theorem nondecreasing (hs : Independent A s) (ht : Shortest A s t) (hu : Gain A t u) :
    distance s t ≤ distance t u := (comparison A).mono hs ht hu

theorem nonreuse {k d : ℕ} (h : Phase A s t k d) (hu : Gain A t u) :
    d + 2 * ((s ∆ t) ∩ (t ∆ u)).card ≤ distance t u :=
  h.reuse (comparison A) hu

theorem consecutive {k d : ℕ} (h : Phase A s t k d) (hu : Gain A t u)
    (hd : distance t u = d) :
    Disjoint (s ∆ t) (t ∆ u) ∧ Phase A s u (k+1) d ∧ Shortest A t u :=
  h.append (comparison A) hu hd

theorem Route.weighted {l : List (Selection n)} (h : Route A s l t) :
    ∑ q ∈ Finset.Icc 1 r, (lengths s l q : ℝ) ≤ r * (1 + Real.log r) :=
  h.work (comparison A)

namespace Reference

variable [Fintype F] [DecidableEq F]

theorem correctness_and_progress (A : PairMatrix F r n) :
    Optimal A (solve A) ∧ (run A).1.length = (solve A).card ∧
    (∀ q ∈ Finset.Icc 1 r, q * lengths ∅ (run A).1 q ≤ r) ∧
    ∑ q ∈ Finset.Icc 1 r, (lengths ∅ (run A).1 q : ℝ) ≤ r * (1 + Real.log r) :=
  ⟨correct A, count A, (route A).deficit (comparison A), (route A).weighted⟩

end Reference

end UMP
