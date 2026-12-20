import UMP.CostRectQueue
import UMP.UnitBatchExec

/-! # Physical rows for the first greedy pass

The runtime state stores a materialized table, factor array references
and the number of pending factors. The counters of the reference proof
are absent. Both pivot rows are snapshotted *before* the first push.
-/
namespace UMP.UnitOne
open UnitPhase.Buffered Virtual Rect.Scalar
variable {F : Type} [Field F] {r n b : ℕ}

structure Live (F : Type) (r n : ℕ) where
  base : Matrix (Fin r) (Fin (n*2)) F
  pending : List (Buffer.Factor F r (n*2))
  fill : ℕ

def Live.table (B : Live F r n) : Table F r n := ⟨B.base,B.pending,0,0⟩

/-- Projection used only in the comparison to the reference pass. -/
def live (B : Table F r n) : Live F r n := ⟨B.base,B.pending,B.pending.length⟩

/-- The two column digits are quotient and remainder by two. Converting
the remainder to a bit costs one comparison, then the input read, write,
increment and test. Each row stores a reference. Setup includes the
width multiplication, two loop headers and empty queue initialization. -/
def load (A : PairMatrix F r n) : Live F r n × ℕ :=
  (⟨Rect.table (fun i j => A i ((addr n).symm j)), [],0⟩,5+r*(5+(n*2)*7))

omit [Field F] in
theorem load_eq (A : PairMatrix F r n) :
    (load A).1 = live (initialBuffer A) := by
  have e : Rect.table (fun i j => A i ((addr n).symm j)) = A.submatrix id (addr n).symm := by
    ext i j
    simp
  simp only [load,e,live,initialBuffer,Buffer.init,List.length_nil]

/-- Both snapshot loops use the charged single-cell probe. The column
address needs an explicit bit conversion, multiplication and addition. -/
def column (B : Live F r n) (i : Fin n) (d : Bool) : Vector F r × ℕ :=
  let j := addr n (i,d)
  let f := fun z => Queue.probe B.table z j
  (Vector.ofFn fun z => (f z).1, 5 + ∑ z, ((f z).2 + 3))

def row (B : Live F r n) (x : Fin r) : Vector F (n*2) × ℕ :=
  let f := fun j => Queue.probe B.table x j
  (Vector.ofFn fun j => (f j).1, 2 + ∑ j, ((f j).2 + 3))

theorem column_spec (B : Table F r n) (i : Fin n) (d : Bool) (hs : B.pending.length < b) :
    (column (live B) i d).1.get = col B i d ∧
    (column (live B) i d).2 ≤ 5+r*(8*b) := by
  constructor
  · funext z
    rw [col_eq,view_apply]
    simp only [column, Rect.vec_get,(Queue.probe_spec _ _ _).1]
    rfl
  · simp only [column,(Queue.probe_spec _ _ _).2,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,Live.table,live]
    gcongr
    omega

theorem row_spec (B : Table F r n) (x : Fin r) (hs : B.pending.length < b) :
    (row (live B) x).1.get = Buffer.snapshot B x ∧
    (row (live B) x).2 ≤ 2+(n*2)*(8*b) := by
  constructor
  · funext j
    simp only [row,Buffer.snapshot,Rect.vec_get,(Queue.probe_spec _ _ _).1,Buffer.read_eq]
    rfl
  · simp only [row,(Queue.probe_spec _ _ _).2,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,Live.table,live]
    gcongr
    omega

namespace Cell
def read (v : Vector F r) (i : Fin r) : F × ℕ := (v.get i,1)

def delta (x y : Fin r) : F × ℕ := (if x = y then 1 else 0,2)

def mul (x y : F × ℕ) : F × ℕ := (x.1*y.1,x.2+y.2+1)
def sub (x y : F × ℕ) : F × ℕ := (x.1-y.1,x.2+y.2+1)
def div (x y : F × ℕ) : F × ℕ := (x.1/y.1,x.2+y.2+1)

/-- The two divisions use the same scalar determinant. Repeated
vector accesses, including to the pivot coordinates, are all counted. -/
def solve (u v : Vector F r) (x y z : Fin r) : (F × F) × ℕ :=
  let D := sub (mul (read u x) (read v y)) (mul (read u y) (read v x))
  let a := sub (delta z x) (read u z)
  let b := sub (delta z y) (read v z)
  let l := div (sub (mul (a.1,0) (read v y)) (mul (b.1,0) (read u y))) (D.1,0)
  let h := div (sub (mul (read u x) (b.1,0)) (mul (read v x) (a.1,0))) (D.1,0)
  ((l.1,h.1),D.2+a.2+b.2+l.2+h.2)

theorem solve_spec (u v : Vector F r) (x y z : Fin r) :
    solve u v x y z = (UnitBatch.coeff u.get v.get x y z,27) := rfl
end Cell

/-- Copying both coefficient components takes two writes per iteration.
Factor records retain references to the stored components and rows. -/
def factors (B : Live F r n) (u v : Vector F r) (x y : Fin r) :
    (Buffer.Factor F r (n*2) × Buffer.Factor F r (n*2)) × ℕ :=
  let a := Vector.ofFn fun z => (Cell.solve u v x y z).1
  let h := row B x
  let t := row B y
  (((fun z => (a.get z).1,h.1.get),(fun z => (a.get z).2,t.1.get)),
    2+(∑ z, ((Cell.solve u v x y z).2 + 4))+h.2+t.2+4)

theorem factors_spec (B : Table F r n) (u v : Vector F r) (x y : Fin r)
    (hs : B.pending.length < b) :
    let z := factors (live B) u v x y
    [z.1.1,z.1.2] = UnitBatch.updates B u.get v.get x y ∧
      z.2 ≤ 10+r*31+2*((n*2)*(8*b)) := by
  obtain ⟨e,h⟩ := row_spec B x hs
  obtain ⟨f,k⟩ := row_spec B y hs
  simp only [factors,Cell.solve_spec,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,e,f,UnitBatch.updates]
  constructor
  · trivial
  omega

end UMP.UnitOne
