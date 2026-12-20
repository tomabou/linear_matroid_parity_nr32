import UMP.RootVisitsMasks
import UMP.ChainPanelCost

/-!
# Delayed rank-two updates for the numerical stack

The pivot factors are gathered from a single pre-commit table. Each
pending list contains whole pivots. A full batch uses a single rectangular
product of inner dimension twice the number of pivots in the batch.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Cost.ChainPanel

variable {R J F : Type} [Field F]

/-- A column and a row, indexed physically. -/
abbrev Atom (R J F : Type) := (R → F) × (J → F)

structure Buffer (R J F : Type) where
  base : J → R → F
  tail : List (Atom R J F)
  full : ℕ

namespace Buffer

def start (A : J → R → F) : Buffer R J F := ⟨A,[],0⟩

def correction (q : List (Atom R J F)) (v : J) (x : R) : F :=
  (q.map fun a => a.1 x * a.2 v).sum

def read (s : Buffer R J F) (v : J) (x : R) :=
  s.base v x - correction s.tail v x

def left (q : List (Atom R J F)) : Matrix R (Fin q.length) F :=
  Matrix.of fun x i => (q.get i).1 x

def right (q : List (Atom R J F)) : Matrix (Fin q.length) J F :=
  Matrix.of fun i v => (q.get i).2 v

theorem correction_eq (q : List (Atom R J F)) (v : J) (x : R) :
    (left q * right q) x v = correction q v x := by
  simp only [Matrix.mul_apply,left,right,Matrix.of_apply]
  induction q with
  | nil => simp [correction]
  | cons a q ih =>
    refine (Fin.sum_univ_succ (fun j : Fin (q.length+1) => ((a::q).get j).1 x * ((a::q).get j).2 v)).trans ?_
    exact congrArg (fun t => a.1 x * a.2 v + t) ih

theorem start_read (A : J → R → F) : (start A).read = A := by
  funext v x
  simp [read,start,correction]

variable [DecidableEq R] [DecidableEq J]

/-- The two columns and the two rows use exactly the same old reader. -/
def gather (xs : List R) (ys : List J) (A : J → R → F) (i j : J) (e f : R) :
    Atom R J F × Atom R J F :=
  let c := cache xs (A i)
  let d := cache xs (A j)
  let δ := minor2 c d e f
  ((cache xs (fun x => minor2 c d x f / δ),cache ys (fun v => A v e)),
    (cache xs (fun x => minor2 c d e x / δ),cache ys (fun v => A v f)))

def commit (xs : List R) (ys : List J) (s : Buffer R J F) (i j : J) (e f : R) :
    Buffer R J F :=
  let p := gather xs ys s.read i j e f
  let q := p.1 :: p.2 :: s.tail
  if s.tail.length = 2 * s.full then
    let D := left q * right q
    ⟨cache ys (fun v => cache xs (fun x => s.base v x - D x v)),[],s.full+1⟩
  else ⟨s.base,q,s.full⟩

theorem commit_read (xs : List R) (ys : List J) (s : Buffer R J F) (i j : J) (e f : R) :
    (commit xs ys s i j e f).read = correct xs s.read i j e f := by
  funext v x
  unfold commit
  split <;> simp only [read,cache_eq,correction_eq,gather,correct,correction,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> ring

def Sync (s : Buffer R J F) (t : ℕ) : Prop :=
  s.full = (after t).flushed ∧ s.tail.length = 2*(after t).pending

omit [DecidableEq R] [DecidableEq J] [Field F] in
theorem start_sync (A : J → R → F) : (start A).Sync 0 := ⟨rfl,rfl⟩

omit [DecidableEq R] [DecidableEq J] [Field F] in
theorem Sync.flush {s : Buffer R J F} {t : ℕ} (hs : s.Sync t) :
    s.tail.length = 2*s.full ↔ (after t).pending = (after t).flushed := by
  rw [hs.1,hs.2]
  omega

theorem Sync.next (xs : List R) (ys : List J) {s : Buffer R J F} {t : ℕ} (hs : s.Sync t)
    (i j : J) (e f : R) : (commit xs ys s i j e f).Sync (t+1) := by
  simp only [Sync,commit,after,push,hs.flush]
  split <;> simp [hs.1,hs.2,Nat.mul_add]

end Buffer
end UMP.Root.UnitStep.Stack
