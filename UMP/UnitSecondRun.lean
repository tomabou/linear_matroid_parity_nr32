import UMP.UnitSecondCast
import UMP.CostOpening

/-!
# The second sweep at the pseudocode boundary

Decode the actual argument, use the indexed two-panel sweep, and emit
the restored dictionary. The scalar tensor used by every panel is fixed
before the dimensions or any input values are known.
-/
namespace UMP.UnitSecond
open HI.Carry
variable {F : Type} [Field F] [DecidableEq F] {q k : ℕ}

def run (R : Rect.Seed F q k) (hq : 2 ≤ q) (r n : ℕ)
    (x : UnitFirst.Encoded F) : UnitFirst.Encoded F × ℕ :=
  let a := decode r n x
  let b := opening R hq a.1.table
  let c := emit b.1.table
  (c.1,2+a.2+1+b.2+1+c.2)

end UMP.UnitSecond
