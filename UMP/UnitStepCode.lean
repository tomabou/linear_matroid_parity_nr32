import UMP.UnitModel

/-!
# The two loops in the original scalar control language

The first loop executes exactly the supplied count of blocking phases,
starting at layer 2. The second loop stops as soon as the search fails.
The state of both loops consists just of the four exposed arrays. All
dimensions and loop bounds come from the program's own index expressions.
-/
namespace UMP.UnitCost.Phased
open UnitFirst UnitIteration
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q k) (hq : 2 ≤ q)

abbrev Start (F : Type) := ℕ × Encoded F

def shortBody : Code F ((Start F × ℕ) × Encoded F) (Encoded F) :=
  .pipe (.pipe (.both (.both (.bit false) (.pipe (.pipe (.pipe .fst .snd) .inc) .inc))
    .snd) (.nextPhase R hq)) .fst

def longBody : Code F ((Encoded F × ℕ) × Encoded F) (Encoded F × Bool) :=
  .pipe (.both (.both (.bit true) .zero) .snd) (.nextPhase R hq)

def cap : Code F (Encoded F) ℕ :=
  .pipe (.pipe (.both .rows (.pipe (.pipe .zero .inc) .inc)) .quotient) .inc

def short : Code F (Start F) (Encoded F) := .fold .fst .snd (shortBody R hq)

def long : Code F (Encoded F) (Array Bool) :=
  .pipe (.untilStop cap .arg (longBody R hq)) .fst

def chain : Code F (Start F) (Array Bool) := .pipe (short R hq) (long R hq)

def firstAt (r n i : ℕ) (x : Encoded F) :=
  let u := UnitIteration.run R hq r n ((false,i+2),x)
  (u.1.1,11+u.2+1+1+1)

def lastAt (r n : ℕ) (_ : ℕ) (x : Encoded F) :=
  let u := UnitIteration.run R hq r n ((true,0),x)
  (u.1,5+u.2+1)

def sweep (r n i f : ℕ) (x : Encoded F) :=
  iterate (firstAt R hq r n) (List.range' i f) x

def finish (r n i f : ℕ) (x : Encoded F) :=
  stopping (lastAt R hq r n) (List.range' i f) x

def exe (r n : ℕ) (x : Start F) :=
  let a := sweep R hq r n 0 x.1 x.2
  let b := finish R hq r n 0 (r/2+1) a.1
  (b.1.1,(1+1+1+a.2)+(11+1+1+b.2+1+1)+1)

variable (A : PairMatrix F r n)

theorem shortBody_run (a : Start F) (i : ℕ) (x : Encoded F) :
    (shortBody R hq).run A ((a,i),x) = firstAt R hq r n i x := by
  simp only [shortBody,Code.run,firstAt,Nat.reduceAdd]

theorem longBody_run (a : Encoded F) (i : ℕ) (x : Encoded F) :
    (longBody R hq).run A ((a,i),x) = lastAt R hq r n i x := by
  simp only [longBody,Code.run,lastAt,Nat.reduceAdd]

theorem cap_run (x : Encoded F) : cap.run A x = (r/2+1,11) := by
  simp only [cap,Code.run,Nat.reduceAdd]

theorem chain_run (x : Start F) : (chain R hq).run A x = exe R hq r n x := by
  simp only [chain,short,long,Code.run,shortBody_run,longBody_run,cap_run,
    List.range_eq_range',exe,sweep,finish]

end UMP.UnitCost.Phased
