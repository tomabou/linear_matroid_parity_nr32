import UMP.UnitStepBudget

/-!
# Splitting the bill of an actual execution by operation

This independent projection is for inspection. It records neither
reference events nor a second witness of optimality. Collapsing it
recovers the exact value and cost, on arbitrary dictionaries, including
the final unsuccessful call. The program does not have to keep the log.
-/
namespace UMP.UnitCost.Receipt
open UnitSearch UnitRoot UnitFirst
variable {F : Type} [Field F] [DecidableEq F] {r n q d : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q d) (hq : 2 ≤ q)

inductive Kind
  | partition | reduction | first | second | positions | boundary | decode | emit | search
  | freeze | walls | root | trail | exchange | mask | control
  deriving DecidableEq, Repr

abbrev Line := Kind × ℕ
abbrev Report (X : Type) := X × List Line

def amount (es : List Line) := (es.map Prod.snd).sum

def collapse {X : Type} (w : Report X) := (w.1,amount w.2)

@[simp] theorem amount_cons (k : Kind) (i : ℕ) (l : List Line) :
    amount ((k,i)::l) = i + amount l := rfl

@[simp] theorem amount_nil : amount [] = 0 := rfl

@[simp] theorem amount_append (l u : List Line) : amount (l ++ u) = amount l + amount u := by
  simp [amount]

theorem component (l : List Line) (k : Kind) (i : ℕ) (h : (k,i) ∈ l) : i ≤ amount l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h|h
    · subst x
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

def single (T : Stored.Packed F s Z) : Report (UnitSecond.Input F r n × Bool) :=
  let z := launch T (r/2)
  match z.1 with
  | .done _ => ((⟨s,Z,T⟩,true),[(.search,z.2),(.control,100)])
  | .hit p _ x y =>
    let d := UnitSearch.decode s Z (p.desk.word x) (p.desk.word y)
    let e := UnitRestore.exchange R hq d.1.1 d.1.2 T
    ((⟨d.1.1,d.1.2,e.1⟩,false),[(.search,z.2),(.trail,d.2),(.exchange,e.2),(.control,100)])

def resume (a : Report (UnitSecond.Input F r n × Bool)) : UnitIteration.Result F r n :=
  (a.1.1,a.1.2,amount a.2)

theorem single_eq (T : Stored.Packed F s Z) :
    resume (single R hq T) = UnitIteration.single R hq T := by
  unfold single UnitIteration.single
  dsimp only
  cases (launch T (r/2)).1 <;>
    simp only [resume,amount_cons,amount_nil,Nat.add_zero,Nat.add_assoc]

def short (T : Stored.Packed F s Z) (i : ℕ) : Report (UnitSecond.Input F r n) :=
  let z := launch T (i+1)
  match z.1 with
  | .done _ => (⟨s,Z,T⟩,[(.search,z.2),(.control,100)])
  | .hit p j _ _ =>
    let a := UnitWall.prepare s Z p
    let b := UnitWall.stock a.1
    let w := UnitRoot.machine R hq a.1 b.1 s Z j
    let e := UnitRestore.exchange R hq w.1.last w.1.active T
    (⟨w.1.last,w.1.active,e.1⟩,
      [(.search,z.2),(.freeze,a.2),(.walls,b.2),(.root,w.2),(.control,100),
       (.exchange,e.2),(.control,100)])

theorem short_eq (T : Stored.Packed F s Z) (i : ℕ) :
    collapse (short R hq T i) = UnitLater.turn R hq T i := by
  unfold short UnitLater.turn
  dsimp only
  cases (launch T (i+1)).1 <;>
    simp only [collapse,amount_cons,amount_nil,UnitRoot.solveHit,Nat.add_zero,Nat.add_assoc]

def phase (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) :
    Report (UnitSecond.Input F r n × Bool) :=
  if tail then single R hq T else
    let z := short R hq T i
    ((z.1,false),z.2)

theorem phase_eq (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) :
    resume (phase R hq T tail i) = UnitIteration.phase R hq T tail i := by
  cases tail with
  | true => exact single_eq R hq T
  | false =>
    simp only [phase,UnitIteration.phase,Bool.false_eq_true,ite_false,← short_eq,collapse,resume]

def frame (r n : ℕ) (x : (Bool × ℕ) × Encoded F) : Report (Encoded F × Bool) :=
  let d := UnitSecond.decode r n x.2
  let z := phase R hq d.1.table x.1.1 x.1.2
  let b := UnitSecond.emit z.1.1.table
  ((b.1,z.1.2),(.decode,d.2)::z.2 ++ [(.emit,b.2),(.control,12)])

theorem frame_eq (r n : ℕ) (x : (Bool × ℕ) × Encoded F) :
    collapse (frame R hq r n x) = UnitIteration.run R hq r n x := by
  unfold UnitIteration.run
  dsimp only
  rw [← phase_eq]
  simp only [frame,resume,collapse,amount_append,amount_cons,amount_nil,Nat.add_zero,
    Nat.add_assoc]

end UMP.UnitCost.Receipt
