import UMP.UnitCellIndex
import UMP.UnitRanks
import Mathlib.Data.Nat.Pairing

/-! # Saturating addresses for two scalar keys -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


/-- The one-past-the-end value is reserved for an unsuccessful read.
No product greater than the given area is required. -/
def pairStep (m x y : ℕ) :=
  let test := Code.lt.run A (x,y)
  if test.1 then
    let u := Code.timesTo.run A (m,y,y)
    let z := Code.plusTo.run A (m,u.1,x)
    (z.1,test.2 + u.2 + z.2 + 10)
  else
    let u := Code.timesTo.run A (m,x,x)
    let v := Code.plusTo.run A (m,u.1,x)
    let z := Code.plusTo.run A (m,v.1,y)
    (z.1,test.2 + u.2 + v.2 + z.2 + 13)

theorem clip_pair (m x y : ℕ) :
    min m (Nat.pair (min m x) (min m y)) = min m (Nat.pair x y) := by
  by_cases p : m ≤ x
  · rw [min_eq_left p]
    exact (min_eq_left (Nat.left_le_pair m _)).trans (min_eq_left
      (p.trans (Nat.left_le_pair x y))).symm
  by_cases q : m ≤ y
  · rw [min_eq_left q]
    exact (min_eq_left (Nat.right_le_pair _ m)).trans (min_eq_left
      (q.trans (Nat.right_le_pair x y))).symm
  rw [min_eq_right (le_of_not_ge p),min_eq_right (le_of_not_ge q)]

theorem pairStep_eq (m x y : ℕ) :
    let a := pairStep A m (min m x) (min m y)
    a.1 = min m (Nat.pair x y) ∧ a.2 ≤ 20 := by
  suffices h : ∀ u v : ℕ,
      (pairStep A m u v).1 = min m (Nat.pair u v) ∧ (pairStep A m u v).2 ≤ 20 from
    ⟨(h _ _).1.trans (clip_pair _ _ _),(h _ _).2⟩
  intro u v
  simp only [pairStep,Code.run,decide_eq_true_eq,Nat.pair]
  split <;> dsimp only <;> omega

/-- A low tag bit distinguishes the two constructors of a sum. -/
def bitStep (m x : ℕ) (b : Bool) :=
  let u := Code.plusTo.run A (m,x,x)
  let v := Code.plusTo.run A (m,u.1,b.toNat)
  (v.1,u.2+v.2+8)

theorem bitStep_eq (m x : ℕ) (b : Bool) :
    bitStep A m (min m x) b = (min m (x+x+b.toNat),12) := by
  simp only [bitStep,Code.run,Prod.mk.injEq]
  exact ⟨by omega, trivial⟩

end UMP.UnitCost.DirectIndex
