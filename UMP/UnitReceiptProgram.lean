import UMP.UnitProgram
import UMP.UnitReceiptLoops

/-! # The itemized execution through reduction, early return and lifting -/
namespace UMP.UnitCost.Receipt
open UnitSearch UnitRoot UnitAlphabet Complete
variable {F : Type} [Field F] [DecidableEq F] {r n q d m : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q d) (hq : 2 ≤ q)

variable (A : PairMatrix F r n)

def opening : Report (Front.State F) :=
  let a := UnitOne.run R hq A
  let b := UnitSecond.run R hq r n a.1
  let c := Positions.compact.run A b.1.2.1
  (((),b.1,c.1),[(.first,a.2),(.second,b.2),(.positions,c.2),(.control,10)])

theorem opening_eq : collapse (opening R hq A) = (Prefix.prepare R hq).run A () := by
  simp only [opening,collapse,amount_cons,amount_nil,Prefix.prepare,Code.run,Prod.mk.injEq,
    true_and]
  omega

def finish (x : Front.State F) : Report (Array Bool) :=
  let b := Boundary.rounds.run A ()
  let z := phases R hq r n (b.1,x.2.1)
  (z.1,(.boundary,b.2)::z.2 ++ [(.control,7)])

theorem finish_eq (x : Front.State F) :
    collapse (finish R hq A x) = (more R hq).run A x := by
  rw [more_eq]
  simp only [← phases_eq,collapse,finish,amount_append,amount_cons,amount_nil,
    Prod.mk.injEq,true_and]
  omega

def process : Report (Array Bool) :=
  let z := opening R hq A
  let t := Prefix.stop.run A z.1
  let rest : Report (Array Bool) :=
    if t.1 then (z.1.2.1.1,[(.mask,5)]) else finish R hq A z.1
  (rest.1,z.2 ++ ((.boundary,t.2)::(.control,2)::rest.2))

theorem process_eq : collapse (process R hq A) = (core R hq).run A () := by
  rw [core,Prefix.resume,Code.run]
  simp only [← opening_eq,process,Code.run,collapse,amount_append,amount_cons]
  cases eq : (Prefix.stop.run A (opening R hq A).1).1 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,← finish_eq,collapse,Prod.mk.injEq,true_and]
    omega
  | true =>
    simp only [ite_true,Front.mask,Code.run,amount_cons,amount_nil,Prod.mk.injEq,true_and]
    omega

variable (L : Letters F m)

def bill : Report (Array Bool) :=
  let a := (Split.directory L).run A ()
  let input := indexed A a.1.1 a.1.2.1
  let z := process R hq input
  let out := Split.spread.run A (a.1.2.2,z.1)
  let copy := Reindex.copy.run A (a.1.1,a.1.2.1)
  (out.1, (.partition,a.2)::(.reduction,copy.2)::z.2 ++
    [(.mask,out.2),(.control,26)])

theorem bill_eq :
    collapse (bill R hq A L) = (program L R hq).run A () := by
  rw [program,Split.wrap_eval]
  simp only [bill,← process_eq,Reindex.copy_run,collapse,amount_append,amount_cons,amount_nil,
    Prod.mk.injEq,true_and]
  omega

/-- Replacing the rebinding rule by elementary tabulation gives
the same input and consumes exactly its allotted number of units. -/
theorem scalar_budget :
    let a := (Split.directory L).run A ()
    let t := Reindex.copy.run A (a.1.1,a.1.2.1)
    a.2 + t.2 + 26 ≤ ((program L R hq).run A ()).2 := by
  rw [← bill_eq]
  simp only [bill,collapse,amount_append,amount_cons,amount_nil]
  omega

end UMP.UnitCost.Receipt
