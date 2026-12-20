import UMP.UnitTriScalar
import UMP.CostRectArray

/-! # Numeric array operators used inside the length-three phase

Each call computes an array and a sum over exactly its scalar evaluations.
UnitTriGrid verifies agreement of the value and cost with the interpreter.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Gather
open Rect.Scalar.Tile
variable {F : Type} [Field F] {q h a b c : ℕ}

abbrev Grid (F : Type) := Array (Array F)
abbrev Rebase (F : Type) := (ℕ × ℕ × ℕ) × Grid F × Grid F × Grid F

theorem grid_rows (M : Matrix (Fin a) (Fin c) F) :
    arrayGrid a c (toRows M) = M := by
  ext i j
  simp [arrayGrid,arrayCell,toRows]

theorem cell_rows (M : Matrix (Fin a) (Fin c) F) (i : Fin a) (j : Fin c) :
    (arrayCell (toRows M) i j).1 = M i j :=
  congrFun (congrFun (grid_rows M) i) j

/-- The cost of a cell query includes the two guarded array reads
and the projections, formation of pairs and default values in the
code expansion. Subtracting two cells also passes the two addresses. -/
def closedDifference (X Y : Grid F) (i j : ℕ) : F × ℕ :=
  let x := arrayCell X i j
  let y := arrayCell Y i j
  (x.1-y.1, (x.2+17+14)+(y.2+17+14)+3)

def closedSubtract (X Y : Grid F) (a c : ℕ) : Grid F × ℕ :=
  let z := closedDifference X Y
  (Array.ofFn fun i : Fin a => Array.ofFn fun j : Fin c => (z i j).1,
    3+2+∑ i : Fin a, (5+2+(∑ j : Fin c, ((z i j).2+3))+3))

theorem closedSubtract_spec (X Y : Grid F) (a c : ℕ) :
    closedSubtract X Y a c =
      (toRows (arrayGrid a c X - arrayGrid a c Y),5+a*(10+76*c)) := by
  apply Prod.ext
  · rfl
  · simp [closedSubtract,closedDifference,arrayCell,Finset.sum_const,smul_eq_mul]
    ring_nf
    simp

variable (seed : Rect.Seed F q h) (hq : 2 ≤ q)

/-- The dimensions, argument assembly and bindings have constant
cost. Rectangular work is measured inside the same array product. -/
def closedRebase (z : Rebase F) : Grid F × ℕ :=
  let p := arrayProduct seed hq (z.1,z.2.2)
  let d := closedSubtract z.2.1 p.1 z.1.1 z.1.2.2
  (d.1,p.2+21+d.2)

theorem closedRebase_spec (X Y Z : Grid F) (a b c : ℕ) :
    let p := arrayProduct seed hq ((a,b,c),X,Y)
    closedRebase seed hq ((a,b,c),Z,X,Y) =
      (toRows (arrayGrid a c Z - arrayGrid a b X * arrayGrid b c Y), p.2+26+a*(10+76*c)) := by
  simp only [closedRebase,closedSubtract_spec,arrayProduct_eq,grid_rows]
  congr 1
  omega

end UMP.Root.UnitStep.Stack.Buffer.Gather
