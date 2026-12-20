import UMP.UnitScratchBatch

/-!
# The base read of the HI table

Read the two membership bits and the line by its two physical indices.
Both kinds of row contain ordinary arrays of pairs of field elements.
No test of set membership, rank, or matrix equality is used. The
external matrix parameter is immaterial to each scalar instruction.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

def choose : Code F (Bool × X × X) X :=
  .branch .fst (.pipe .snd .snd) (.pipe .snd .fst)

theorem choose_run (b : Bool) (t : X × X) :
    choose.run A (b,t) = (if b then t.2 else t.1,5) := by
  cases b <;> simp only [choose,Code.run,Bool.false_eq_true,ite_false,ite_true]

def bit (a : Array Bool) (i : ℕ) :=
  (Code.read (F:=F)).run A ((a,i),false)

def fieldAt (a : Row F) (j : ℕ) (t : Bool) :=
  let v := (Code.read (F:=F)).run A ((a,j),(0,0))
  let w := choose.run A (t,v.1)
  (w.1,v.2+w.2+2)

def pairAt (e : Encoded F) (i : ℕ) (u : Bool) (j : ℕ) (t : Bool) :=
  let a := bit A e.1 i
  let b := bit A e.1 j
  let p := (Code.read (F:=F)).run A ((e.2.2.1,i),(#[],#[]))
  let y := choose.run A (u,p.1)
  let v := fieldAt A y.1 j t
  (if a.1 then (if b.1 then 0 else v.1) else 0, a.2+b.2+p.2+y.2+v.2+12)

def singleAt (e : Encoded F) (i j : ℕ) (t : Bool) :=
  let a := bit A e.2.1 i
  let b := bit A e.1 j
  let y := (Code.read (F:=F)).run A ((e.2.2.2,i),#[])
  let v := fieldAt A y.1 j t
  (if a.1 then (if b.1 then 0 else v.1) else 0, a.2+b.2+y.2+v.2+12)

/-- Three tag tests suffice to distinguish all supported cases. -/
def base (e : Encoded F) (x y : Node n r N) :=
  let z := match x,y with
    | .inl (i,b), .inl (j,t) => pairAt A e i.val b j.val t
    | .inr (.inl i), .inl (j,t) => singleAt A e i.val j.val t
    | _,_ => (0,1)
  (z.1,z.2+4)

theorem bit_read (t : Selection N) (i : Fin N) :
    bit A (Array.ofFn fun j : Fin N => decide (j ∈ t)) i.val = (bits t i,2) := by
  simp [bit,Code.run,bits,side_eq]

theorem field_read (a : Stored.Line F n) (j : Fin n) (t : Bool) :
    fieldAt A a.toArray j.val t = (if t then a[j.val].2 else a[j.val].1,9) := by
  simp [fieldAt,choose_run,Code.run,Vector.getElem_toArray]

theorem field_zero (j : ℕ) (t : Bool) : fieldAt A #[] j t = (0,9) := by
  simp [fieldAt,choose_run,Code.run]

end UMP.UnitCost.ProbeCell
