import UMP.UnitCellFlags

/-!
# Executing the actual cell arithmetic on packed buffers

Each leaf invokes the checked two-array lookup. Only the selected arm
of a conditional is visited. Each internal node pays for the scalar
instructions as well as its branch or bindings. This interpreter will
be used only on the fixed insertion and deletion expressions.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Cells
def invert (x : F) :=
  let b := Code.isZero.run A x
  if b.1 then (0,b.2+3)
  else
    let z := Code.div.run A (1,x)
    (z.1,b.2+z.2+5)

theorem invert_spec (x : F) :
    (invert A x).1 = (reciprocal x).1 ∧ (invert A x).2 ≤ 80*(reciprocal x).2 := by
  by_cases h : x = 0 <;> simp [invert,Code.run,reciprocal,h]

def same (x y : Site n r N) := Code.eq.run A (wallID x,wallID y)

theorem same_spec (x y : Site n r N) :
    same A x y = (decide (x = y),1) := by
  simp [same,Code.run,wallID_inj.eq_iff]

def calcAt (e : Encoded F) (b : Buffers F) (len : ℕ) (a : Condition) :
    Expr (Site n r N) → F × ℕ
  | .read x y =>
    let u := probe A e b len x y
    (u.1,u.2+2)
  | .inv f =>
    let u := calcAt e b len a f
    let v := invert A u.1
    (v.1,u.2+v.2)
  | .neg f =>
    let u := calcAt e b len a f
    let v := Code.sub.run A (0,u.1)
    (v.1,u.2+v.2+5)
  | .mul f g =>
    let u := calcAt e b len a f
    let v := calcAt e b len a g
    let z := Code.mul.run A (u.1,v.1)
    (z.1,u.2+v.2+z.2+5)
  | .sub f g =>
    let u := calcAt e b len a f
    let v := calcAt e b len a g
    let z := Code.sub.run A (u.1,v.1)
    (z.1,u.2+v.2+z.2+5)
  | .masked x u f =>
    let v := flag A a x u
    if v.1 then
      let z := calcAt e b len a f
      (z.1,z.2+v.2+4)
    else (0,v.2+4)
  | .branch x y f g =>
    let v := same A x y
    let z := if v.1 then calcAt e b len a f else calcAt e b len a g
    (z.1,z.2+v.2+4)

end UMP.UnitCost.ProbeCell
