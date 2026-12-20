import UMP.UnitMinor
import UMP.Growth
import UMP.Cost

/-!
# Verified results for the executable solver

For each finite field, the same execution enjoys correctness, a sequence
of shortest basis exchanges and both deficit estimates. These estimates
control the *chosen gains*, not the number of candidates inspected.
-/

namespace UMP
open Finset Dictionary
open scoped Real

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r n : ℕ}

def solve (A : PairMatrix F r n) : Selection n := (UnitPhase.run A).2
def history (A : PairMatrix F r n) := (UnitPhase.run A).1

theorem deterministic_optimal (A : PairMatrix F r n) : Optimal A (solve A) :=
  UnitPhase.correct A

theorem verified_execution (A : PairMatrix F r n) :
    Optimal A (solve A) ∧
    (history A).length = (solve A).card ∧
    (∃ W, Execution A ∅ univ (history A) (solve A) W ∧
      PivotOK (initial A) (solve A) W ∧ (univ \ W).card = 2 * (history A).length) ∧
    (∀ q ∈ Icc 1 r, q * lengths ∅ (history A) q ≤ r) ∧
    (∑ q ∈ Icc 1 r, (lengths ∅ (history A) q : ℝ) ≤ r * (1 + Real.log r)) ∧
    (0 < r → ∑ d ∈ Cost.short r, √(1 + (Cost.multiplicity r (lengths ∅ (history A)) d : ℝ)) ≤
      3 * √(r:ℝ) * (1 + Real.log r)) := by
  have hr : Route A ∅ (history A) (solve A) := UnitPhase.route A
  obtain ⟨W,he⟩ := (from_input A _ _).mp hr
  have hd := hr.deficit (comparison A)
  exact ⟨hr.optimal, by simpa using hr.length.symm, ⟨W,he,he.cumulative (initial A)⟩,
    hd, hr.weighted, fun h => Cost.root_sum_bound h hd⟩

end UMP
