import UMP.HIReadBudget
import UMP.HIConstructBudget

/-!
# One metered execution and its stopped matrix

The explicit factor 3 counts input/label and label/label tests.
It excludes path, representation and pivot arithmetic.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [DecidableEq F] [Fintype V]
  {c : Config V} {r : ℕ} {P : State V F → Prop} {A : V → V → F}

/-- Early returns and full pre-Grow pauses use the same bound. -/
theorem SearchTree.meter (a : c.SearchTree P) (init : P (c.start A))
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (stock : ∀ s, P s → c.Stock s) (pool : ∀ s, P s → PendingPool s)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (rows : (part c.base 0 (c.start A).pool).card ≤ r)
    (cols : (part c.base 1 (c.start A).pool).card ≤ c.input.length)
    (sorted : c.Sorted r) (k : ℕ) :
    let z := measured sorted A k
    z.1 = c.before A k ∧ z.2 ≤ 3*c.input.length*r ∧
      Ensures (fun t =>
        let D := c.frozen t k
        D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A)
        (c.model.Hit P) z.1 := by
  have val := a.measured_result init sorted k
  refine ⟨val,measured_cost sorted k val rows cols (a.inv.allocated init k stock pool ne),?_⟩
  have h := a.audit init support k
  rw [val]
  cases e : c.before A k with
  | hit =>
    rw [e] at h
    exact h
  | done t => exact a.feasible init support e

end UMP.HI.Config
