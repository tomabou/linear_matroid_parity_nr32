import UMP.UnitTriNumeric
import UMP.UnitTriFactor

/-! # Array code for rebasing after a flush

The rectangular product and the subtraction loop are UnitCost.Code
programs. Their counts are obtained from the interpreter. Input factors
and the old base are converted to scalar arrays in UnitTriFlush.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Gather
open UnitCost Rect.Scalar.Tile
variable {F : Type} [Field F] [DecidableEq F] {q h a b c : ℕ}

abbrev Difference (F : Type) := (ℕ × ℕ) × Grid F × Grid F

def cell : Code F (Grid F × ℕ × ℕ) F :=
  let empty : Code F (Grid F × ℕ × ℕ) (Array F) := .tab .zero (.scalar 0)
  let row := Code.pipe (.both (.both .fst (.pipe .snd .fst)) empty) .read
  .pipe (.both (.both row (.pipe .snd .snd)) (.scalar 0)) .read

def subtractAt : Code F ((Difference F × ℕ) × ℕ) F :=
  let d : Code F ((Difference F × ℕ) × ℕ) (Grid F × Grid F) :=
    .pipe (.pipe .fst .fst) .snd
  let p : Code F ((Difference F × ℕ) × ℕ) (ℕ × ℕ) := .both (.pipe .fst .snd) .snd
  let x := Code.pipe (.both (.pipe d .fst) p) cell
  let y := Code.pipe (.both (.pipe d .snd) p) cell
  .pipe (.both x y) .sub

def subtract : Code F (Difference F) (Grid F) :=
  .tab (.pipe .fst .fst) (.tab (.pipe (.pipe .fst .fst) .snd) subtractAt)

theorem cell_spec (X : Grid F) (i j : ℕ) :
    closed cell (X,i,j) = ((arrayCell X i j).1,21) := by
  simp [cell,closed,Code.run,build,arrayCell]

theorem subtractAt_spec (X Y : Grid F) (a c i j : ℕ) :
    closed subtractAt ((((a,c),X,Y),i),j) =
      ((arrayCell X i j).1-(arrayCell Y i j).1,73) := by
  simp [closed,subtractAt,cell,Code.run,build,arrayCell]

theorem subtract_run {r n : ℕ} (A : PairMatrix F r n) (X Y : Grid F) (a c : ℕ) :
    subtract.run A ((a,c),X,Y) =
      (toRows (arrayGrid a c X - arrayGrid a c Y),5+a*(10+76*c)) := by
  simp only [subtract,Code.run,build]
  apply Prod.ext
  · simp [subtractAt,cell,Code.run,build,arrayCell,toRows,arrayGrid]
    rfl
  · simp [subtractAt,cell,Code.run,build,Finset.sum_const,smul_eq_mul]
    ring

theorem subtract_spec (X Y : Grid F) (a c : ℕ) :
    closed subtract ((a,c),X,Y) =
      (toRows (arrayGrid a c X - arrayGrid a c Y),5+a*(10+76*c)) :=
  subtract_run (0 : PairMatrix F 0 0) X Y a c

variable (seed : Rect.Seed F q h) (hq : 2 ≤ q)

/-- Compute the rectangle only once. The loop reads the product and
the current base using two scalar indexed reads for each array. -/
def rebase : Code F (Rebase F) (Grid F) :=
  let dims : Code F (Rebase F) (ℕ × ℕ × ℕ) := .fst
  let D : Code F (Rebase F) (Grid F) :=
    .pipe (.both dims (.pipe .snd .snd)) (.rect seed hq)
  let size := Code.both (Code.pipe dims .fst) (.pipe (.pipe dims .snd) .snd)
  .pipe (.both size (.both (.pipe .snd .fst) D)) subtract

theorem rebase_run {r n : ℕ} (A : PairMatrix F r n) (X Y Z : Grid F) (a b c : ℕ) :
    (rebase seed hq).run A ((a,b,c),Z,X,Y) = closedRebase seed hq ((a,b,c),Z,X,Y) := by
  simp only [rebase,Code.run,subtract_run,closedRebase,closedSubtract_spec]
  congr 1
  omega

theorem rebase_spec (X Y Z : Grid F) (a b c : ℕ) :
    let p := arrayProduct seed hq ((a,b,c),X,Y)
    closed (rebase seed hq) ((a,b,c),Z,X,Y) =
      (toRows (arrayGrid a c Z - arrayGrid a b X * arrayGrid b c Y), p.2+26+a*(10+76*c)) := by
  rw [closed,rebase_run]
  exact closedRebase_spec seed hq X Y Z a b c

end UMP.Root.UnitStep.Stack.Buffer.Gather
