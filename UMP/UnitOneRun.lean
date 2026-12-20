import UMP.UnitOnePass
import UMP.UnitFirstPack

/-! # A fixed unit-cost routine for the initial dictionary

The buffer capacity comes from consecutive integer square tests. The
greedy pass, final partial flush and row reindexing operate only on
stored scalars, indices and references. A zero height is handled before
search. No rank, independence or optimality test is run as an oracle.
-/

namespace UMP.UnitOne
open UnitPhase.Buffered Virtual Rect.Scalar
variable {F : Type} [Field F] [DecidableEq F] {r n q k b : ℕ}
variable (R : Rect.Seed F q k) (hq : 2 ≤ q)

def finish (A : PairMatrix F r n) (hr : 0 < r) (hb : 0 < b) :
    UnitFirst.Encoded F × ℕ :=
  let B := load A
  let a := UnitFirst.start r n
  let s := pass R hq hr hb (List.finRange n) a.1 B.1
  let t := Queue.flush R hq hr hb s.buf.table
  let u := UnitFirst.emit s.book t.grid
  (u.1,1+B.2+a.2+s.steps+t.steps+u.2)

/-- Each absent pair gets one bit and two empty row references. -/
private def empty (F : Type) (n : ℕ) : UnitFirst.Encoded F × ℕ :=
  ((Array.replicate n false,#[],Array.replicate n (#[],#[]),#[]),2+2*2+n*(3+4))

def run (A : PairMatrix F r n) : UnitFirst.Encoded F × ℕ :=
  if hr : 0 < r then
    let d := Tile.squareLoop r r 0
    if hb : 0 < d.1 then
      let z := finish R hq A hr hb
      (z.1,4+d.2+z.2)
    else
      let z := empty F n
      (z.1,4+d.2+z.2)
  else
    let z := empty F n
    (z.1,1+z.2)

theorem run_eq (A : PairMatrix F r n) (hr : 0 < r) :
    let z := finish R hq A hr (show 0 < rootUp r from Nat.succ_pos _)
    (run R hq A).1 = z.1 ∧ (run R hq A).2 ≤ 7+5*r+z.2 := by
  obtain ⟨e,h⟩ := Tile.square_start hr
  have pos : 0 < (Tile.squareLoop r r 0).1 := by rw [e]; exact Nat.succ_pos _
  have eq (t : ℕ) (ht : 0 < t) (he : t = rootUp r) :
      finish R hq A hr ht = finish R hq A hr (show 0 < rootUp r from Nat.succ_pos _) := by
    subst t
    rfl
  dsimp only [run]
  rw [dite_eq_left hr]
  rw [dite_eq_left pos]
  dsimp only
  rw [eq _ pos e]
  exact ⟨rfl,by omega⟩

end UMP.UnitOne
