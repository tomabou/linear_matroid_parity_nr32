import UMP.UnitPadTick

/-! # Amortization-free payment for both complete mark and erase cycles -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Config

variable [DecidableEq V] (d : Guide V)

theorem visits (n : ℕ) (x y : V) (h l : List V) :
    let z := ascend d n x y h l
    200*(z.1.high.length+z.1.low.length) ≤ 200*(h.length+l.length)+z.2 := by
  induction n generalizing x y h l with
  | zero => dsimp only [ascend]; omega
  | succ n ih =>
    simp only [ascend]
    split
    · dsimp only; omega
    split
    · have e := ih x (d.prev y) h (d.block y::l)
      rw [List.length_cons] at e
      dsimp only; omega
    have e := ih (d.prev x) y (d.block x::h) l
    rw [List.length_cons] at e
    dsimp only; omega

/-- A scalar allowance of 17 per write plus a final guard per pass,
as in the single-buffer paint routine. -/
def cycle (l : List V) := 2*(17*l.length+1)

theorem allowance (n : ℕ) (x y : V) (name : V → V) :
    let z := ascend d n x y [] []
    2*(cycle z.1.high + cycle (z.1.groups name)) ≤ z.2+76 := by
  have v := visits d n x y [] []
  simp only [List.length_nil] at v
  simp only [cycle,Arms.groups,Arms.arr]
  split <;> simp only [List.length_cons,List.length_append] <;> omega

end UMP.UnitSearch.Direct
