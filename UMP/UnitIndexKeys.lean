import UMP.UnitIndexLayout
import UMP.UnitTickets
import UMP.UnitPaths

/-! # The seven key types of terminal and witness tables -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Layout
open HI.PhaseLink Shell.Chain.Probe

def node (n r N : ℕ) : Layout (Node n r N) :=
  ((fin n).both flag).either ((fin r).either ((fin (N+1)).both flag))

def slot (n r N : ℕ) : Layout (ID n r N) := scalar.both (node n r N)

abbrev Raw (n r N : ℕ) :=
  (Fin n × Bool) ⊕ (ID n r N × ℕ) ⊕ (ID n r N × ℕ × Option ℕ) ⊕ Unit

def fields : Tag n r N → Raw n r N
  | .atom x b => .inl (x,b)
  | .enter q k => .inr (.inl (q,k))
  | .exit q k i => .inr (.inr (.inl (q,k,i)))
  | .helper => .inr (.inr (.inr ()))

theorem fields_inj : Function.Injective (fields (n:=n) (r:=r) (N:=N)) := by
  intro x y
  cases x <;> cases y <;> simp [fields]

def tag (n r N : ℕ) : Layout (Tag n r N) :=
  let q := slot n r N
  let a := (fin n).both flag
  let b := q.both scalar
  let c := q.both (scalar.both scalar.opt)
  (a.either (b.either (c.either unit))).map fields fields_inj 18

def position (m : ℕ) : Layout (Position m) :=
  (fin m).either ((fin m).either flag)

/-- Monomorphic bounds, independent of the numbers of columns, rows,
grades and entries. These cover name tables, the special test cell,
the ordinary matrix, graded representatives, both kinds of predecessor
links, and the ordered pair witnessing a projected edge. -/
theorem fees (n r N m v : ℕ) :
    (tag n r N).fee ≤ 300 ∧
    (tag n r N).opt.fee ≤ 300 ∧
    ((tag n r N).both (tag n r N)).fee ≤ 540 ∧
    ((tag n r N).both scalar).fee ≤ 300 ∧
    (position m).fee ≤ 64 ∧
    ((position m).both (position m)).fee ≤ 128 ∧
    ((fin v).both (fin v)).fee ≤ 64 := by
  simp only [tag,slot,node,fin,position,scalar,both,either,flag,opt,unit,map]
  decide
end Layout

end UMP.UnitCost.DirectIndex
