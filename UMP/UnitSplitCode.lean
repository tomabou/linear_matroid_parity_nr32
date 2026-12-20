import UMP.UnitSplitLift
import UMP.UnitReindex

/-!
# Compress, run on indexed input, and undo the renaming

This is an expression of the scalar language. In particular the
classification and the final scatter are both programs, and the
rebinding of the input pays the exact cost of Reindex.copy.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (L : UnitAlphabet.Letters F q)
open Dedup
open Positions

def compression : Compression A (index A L).1 :=
  compressed (directory_spec A L).2.1 (directory_spec A L).1

theorem matrix_eq :
    indexed A (index A L).1 (index A L).2.1 = (compression A L).reduced := by
  ext i j
  obtain ⟨j,b⟩ := j
  have e := direct (directory_spec A L).2.1 j
  let x := atPosition (directory_spec A L).2.1 j
  rw [Reindex.indexed_cell,e,Option.getD_some]
  change cell A i.val x.val b = A i (x,b)
  simp [cell,i.isLt,x.isLt]

def enter (p : Program F) : Code F (Unit × Positions.State) (Array Bool) :=
  let m : Code F (Unit × Positions.State) ℕ := .pipe .snd .fst
  let a : Code F (Unit × Positions.State) Names := .pipe (.pipe .snd .snd) .fst
  .pipe (.both (.both m a) .fst) (.onPairs p)

def wrap (p : Program F) : Program F :=
  let inverse : Code F (Unit × Positions.State) Names := .pipe (.pipe .snd .snd) .snd
  .pipe (.both .arg (directory L)) (.pipe (.both inverse (enter p)) spread)

theorem wrap_eval (p : Program F) :
    let z := (directory L).run A ()
    let y := p.run (indexed A z.1.1 z.1.2.1) ()
    let t := spread.run A (z.1.2.2,y.1)
    (wrap L p).run A () = (t.1,z.2+copyFee z.1.1 r+y.2+t.2+26) := by
  simp only [wrap,enter,Code.run,Prod.mk.injEq,true_and]
  omega

theorem wrap_run (p : Program F) :
    let y := p.run (compression A L).reduced ()
    let u := index A L
    let t := spread.run A (u.2.2,y.1)
    (wrap L p).run A () =
      (t.1,((directory L).run A ()).2+copyFee u.1 r+y.2+t.2+26) := by
  rw [← matrix_eq]
  exact wrap_eval A L p

def extra (q : ℕ) := 128+175*q

theorem overhead (ad : Admissible A) (bits : Array Bool) :
    ((directory L).run A ()).2 + copyFee (index A L).1 r +
      (spread.run A ((index A L).2.2,bits)).2 + 26 ≤ extra q * (2*n) * r := by
  have c := (directory_spec A L).2.2
  have s := (spread_spec A (index A L).2.2 bits).2.1
  have m : (index A L).1 ≤ n := (compression A L).count_le
  have hr := ad.1
  have hn : 0 < n := by have := UnitSearch.dim ad; omega
  have nr := Nat.le_mul_of_pos_right n hr
  have rn := Nat.le_mul_of_pos_left r hn
  have small := Nat.mul_le_mul_left q rn
  unfold copyFee extra
  unfold perRow at c
  nlinarith only [c,s,m,hr,hn,nr,rn,small,Nat.mul_le_mul_right r m,
    Nat.zero_le (q*n*r)]

end UMP.UnitCost.Split
