import UMP.CostCursorStack
import UMP.RootSweepBuffer

/-!
# From a logical column read to pending outer products

The base grid and each previously gathered factor are direct-indexed scalar
arrays. For each panel in a comparison, the private copy of both columns
is the only point requiring reads from the delayed table. This refinement
exhibits the scalar loop and the precise multiplicative conversion for
these logical probes. Factor construction, full flush and mask costs are
not part of this conversion.
-/

namespace UMP.Root.UnitStep.Stack.ScanCost
open UMP.Cost.ChainPanel

variable {F J R S T : Type} [Field F]

/-- Zero initialization and a final test. Each atom pays for the test,
two reference loads, two scalar loads, product, sum and cursor advance. -/
def correction (j : J) (i : R) : List (Atom R J F) → F × ℕ
  | [] => (0,1+1)
  | a::as =>
    let t := correction j i as
    (a.1 i * a.2 j + t.1,1+2+2+1+1+1+t.2)

theorem correction_spec (j : J) (i : R) (as : List (Atom R J F)) :
    correction j i as = (Buffer.correction as j i,2+8*as.length) := by
  induction as with
  | nil => simp [correction,Buffer.correction]
  | cons a as ih => simp [correction,ih,Buffer.correction]; omega

/-- The extra two operations read the base scalar and subtract. -/
def readScalar (s : Buffer R J F) (j : J) (i : R) : F × ℕ :=
  let c := correction j i s.tail
  (s.base j i - c.1,1+c.2+1)

theorem readScalar_spec (s : Buffer R J F) (j : J) (i : R) :
    readScalar s j i = (s.read j i,4+8*s.tail.length) := by
  simp [readScalar,correction_spec,Buffer.read]
  omega

variable [DecidableEq R]

def bufferedColumns (s : Buffer R J F) (i j : J) :
    List R → ((R → F) × (R → F)) × ℕ × ℕ
  | [] => ((fun _ => 0,fun _ => 0),1,0)
  | x::xs =>
    let t := bufferedColumns s i j xs
    let a := readScalar s i x
    let b := readScalar s j x
    ((Function.update t.1.1 x a.1,Function.update t.1.2 x b.1),
      1+1+2+1+t.2.1,a.2+b.2+t.2.2)

theorem bufferedColumns_spec (s : Buffer R J F) (i j : J) (xs : List R) :
    let t := columns (s.read i) (s.read j) xs
    bufferedColumns s i j xs = (t.1,t.2.1,t.2.2*(4+8*s.tail.length)) := by
  induction xs with
  | nil => simp [columns,bufferedColumns]
  | cons x xs ih =>
    simp only [bufferedColumns,columns,readScalar_spec,ih,Prod.mk.injEq,true_and]
    ring

/-- Charge only the current panel's filter visits. All lower-level
visits remain available to pay for the child's private snapshots. -/
theorem bufferedColumns_le (s : Buffer R J F) {k : ℕ} (sync : s.Sync k)
    (i j : J) (xs : List R) (all : ∀ i, i ∈ xs) :
    let t := bufferedColumns s i j xs
    t.1 = (s.read i,s.read j) ∧ t.2.1 = 5*xs.length+1 ∧
      t.2.2 ≤ 16*(xs.length*(1+2*(after k).pending)) := by
  rw [bufferedColumns_spec,columns_spec _ _ _ all,sync.2]
  dsimp only
  refine ⟨rfl,rfl,?_⟩
  nlinarith

end UMP.Root.UnitStep.Stack.ScanCost
