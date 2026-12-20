import UMP.UnitModel

/-! # Scalar minor tests for the reverse transfer

The four input cells are those of the already indexed panel. In
addition to the arithmetic expression, reserve a separate allowance for
each of the four indexed requests (including tag decoding, the two
physical representative lookups and the numerical coefficient).
-/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Chain.Probe UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

def test : Code F ((F × F) × F × F) Bool :=
  .pipe (.pipe (.both (.pipe .fst .mul) (.pipe .snd .mul)) .sub)
    (.pipe .isZero .flip)

def minorTest (u v : C → F) (x y : C) :=
  let z := test.run A ((u x,v y),u y,v x)
  (z.1,4*2400+10+z.2)

theorem test_eq (u v : C → F) (x y : C) :
    minorTest A u v x y = (decide (Restore.minor u v x y ≠ 0),9623) := by
  simp only [minorTest,test,Code.run,Restore.minor]
  apply Prod.ext
  · by_cases h : u x * v y - u y * v x = 0 <;> simp [h]
  · rfl

/-- Short circuit as soon as a nonzero determinant is found. -/
def first (u : C → F) (x y : C) : List R → Option R × ℕ
  | [] => (none,2)
  | i::l =>
    let z := minorTest A u (M i) x y
    if z.1 then (some i,z.2+7)
    else
      let a := first u x y l
      (a.1,z.2+8+a.2)

theorem first_eq (u : C → F) (x y : C) (l : List R) :
    (first A M u x y l).1 =
      l.find? (fun i => decide (Restore.minor u (M i) x y ≠ 0)) ∧
    (first A M u x y l).2 ≤ 2+9631*l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    simp only [first,List.find?_cons,test_eq,List.length_cons]
    cases b : decide (Restore.minor u (M i) x y ≠ 0) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨ih.1,by omega⟩
    · exact ⟨trivial,by omega⟩

end UMP.UnitCost.Transfer
