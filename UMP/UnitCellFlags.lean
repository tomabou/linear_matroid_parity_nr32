import UMP.UnitCellIndex
import UMP.UnitBinOwner

/-!
# Reading a pivot membership bit without expanding a block

An immediate pivot uses four physical numbers. A merge only marks
the block names on the two arms. It needs two references into the
current directory, a reference to the marks and two new numbers. An
undo in the reverse journal does not retain either temporary mask.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

inductive Condition
  | off
  | ends (y z bud tip : ℕ)
  | groups (c : Bins.Columns) (marked : Array Bool) (bud tip : ℕ)

def Condition.test (i : ℕ) : Condition → Bool
  | .off => false
  | .ends y z b t => (i == y || i == z) || i == b || i == t
  | .groups c a b t => a[Bins.name c i]?.getD false || i == b || i == t

def Flags (a : Condition) (p : Site n r N → Bool) :=
  ∀ x, a.test (wallID x) = p x

def check2 (i y z : ℕ) :=
  let w := Code.eq.run A (i,y)
  let t := Code.eq.run A (i,z)
  (w.1 || t.1,w.2+t.2+6)

def inside (i : ℕ) : Condition → Bool × ℕ
  | .off => (false,2)
  | .ends y z b t =>
    let u := check2 A i y z
    let v := check2 A i b t
    (u.1 || v.1,u.2+v.2+5)
  | .groups c a b t =>
    let k := Bins.title.run A (c,i)
    let q := bit A a k.1
    let v := check2 A i b t
    (q.1 || v.1,k.2+q.2+v.2+6)

theorem check2_spec (i y z : ℕ) : check2 A i y z = (i == y || i == z,8) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [check2,Code.run]
  · rfl

theorem inside_spec (a : Condition) (i : ℕ) :
    (inside A i a).1 = a.test i ∧ (inside A i a).2 ≤ 37 := by
  cases a with
  | off => exact ⟨rfl,by change 2 ≤ 37; decide⟩
  | ends y z b t =>
    simp [inside,check2_spec,Condition.test,Bool.or_assoc]
  | groups c v b t =>
    have title : Bins.title.run A (c,i) = (Bins.name c i,21) := rfl
    simp [inside,check2_spec,Condition.test,Bool.or_assoc,title,bit,Code.run]

def flag (a : Condition) (x : Site n r N) (u : Bool) :=
  let z := inside A (wallID x) a
  if u then (z.1,z.2+3) else
    let w := Code.flip.run A z.1
    (w.1,z.2+w.2+3)

theorem flag_spec {a : Condition} {p : Site n r N → Bool} (valid : Flags a p)
    (x : Site n r N) (u : Bool) :
    let z := flag A a x u
    z.1 = decide (p x = u) ∧ z.2 ≤ 41 := by
  obtain ⟨eq,le⟩ := inside_spec A a (wallID x)
  rw [valid] at eq
  cases u <;> cases h : p x <;> simp [flag,Code.run,eq,h] <;> omega

end UMP.UnitCost.ProbeCell
