import UMP.CostLongIndex
import UMP.HIWallRestore

/-! # Traced reindexing of the panel pivot maps

Evaluating a pivot map walks a finite tree of updates and joins. We
evaluate it once for each old row and put the answers in a dense vector.
-/
namespace UMP.Panels.Exec.Buffering
open Dictionary Root.UnitStep.Stack
variable {I J F : Type} [Field F] [DecidableEq I] [DecidableEq F] {q e : ℕ}
    (seed : Rect.Seed F q e) (hq : 2 ≤ q) (xs : List I) (ys : List J)
    (ix : I → ℕ) (iy : J → ℕ)

inductive PivotLog (I J : Type)
  | empty
  | set (i : I) (j : J) (tail : PivotLog I J)
  | or (left right : PivotLog I J)

/-- For a physical dictionary row, compare a tag, a scalar ID and at
most one endpoint bit. An update also pays the constructor test and
the two reference reads. A join tests the constructor and the option. -/
private def PivotLog.eval : PivotLog I J → I → Option J × ℕ
  | .empty, _ => (none,1)
  | .set i j l, x =>
    if x = i then (some j,6)
    else
      let z := l.eval x
      (z.1,6+z.2)
  | .or l r, x =>
    let a := l.eval x
    let b := r.eval x
    (a.1.or b.1, a.2+b.2+2)

private def PivotLog.value (l : PivotLog I J) (x : I) : Option J := (l.eval x).1

private def PivotLog.mass : PivotLog I J → ℕ
  | .empty => 1
  | .set _ _ l => 6+l.mass
  | .or l r => l.mass+r.mass+2

private theorem PivotLog.eval_le (l : PivotLog I J) (x : I) :
    (l.eval x).2 ≤ l.mass := by
  induction l with
  | empty => exact le_rfl
  | set i j l ih =>
    simp only [eval,mass]
    split <;> dsimp only <;> omega
  | or l r ih₁ ih₂ =>
    simp only [eval,mass]
    omega

private theorem PivotLog.set_eq (i : I) (j : J) (l : PivotLog I J) :
    (PivotLog.set i j l).value = Function.update l.value i (some j) := by
  funext x
  by_cases h : x = i <;> simp [value,eval,h]

private inductive Matches {X Y : Type} (limit : ℕ) :
    (Option (X × PivotLog I J) × Y) → (Option (X × (I → Option J)) × Y) → Prop
  | none (bill : Y) : Matches limit (none,bill) (none,bill)
  | some (x : X) (l : PivotLog I J) (bill : Y) (le : l.mass ≤ limit) :
      Matches limit (some (x,l),bill) (some (x,l.value),bill)

/-- In addition to the log evaluation, charge an input test, a row read,
an advance, the option tag and two payload writes, and five operations
to transfer the result to its array slot. -/
private def gatherLog (l : PivotLog I J) : List I → List (Option J) × ℕ
  | [] => ([],1)
  | i :: is =>
    let a := l.eval i
    let z := gatherLog l is
    (a.1 :: z.1, a.2+11+z.2)

private theorem gatherLog_spec (l : PivotLog I J) :
    (gatherLog l xs).1 = xs.map l.value ∧
    (gatherLog l xs).2 ≤ xs.length * (l.mass+11) + 1 := by
  induction xs with
  | nil => simp [gatherLog]
  | cons i is ih =>
    simp only [gatherLog,List.map_cons,ih.1,List.length_cons,Nat.succ_mul]
    exact ⟨rfl,by have := l.eval_le i; omega⟩

def gather (l : PivotLog I J) : (I → Option J) × ℕ :=
  let a := gatherLog l xs
  let b := a.1.toArray
  ((fun i => b[ix i]?.join),a.2)

private theorem gather_spec (l : PivotLog I J) (hx : ∀ i, i ∈ xs) :
    (gather xs (fun i => xs.idxOf i) l).1 = l.value ∧
    (gather xs (fun i => xs.idxOf i) l).2 ≤ xs.length * (l.mass+11) + 1 := by
  refine ⟨?_,(gatherLog_spec xs l).2⟩
  funext i
  simp [gather,(gatherLog_spec xs l).1,List.getElem?_idxOf (hx i)]

def directCapture (M : Matrix I J F) (i : I) (j : J) : Term I J F :=
  let a := (M i j)⁻¹
  let col := xs.toArray.map fun l => if l = i then a - 1 else -(M l j * a)
  let row := ys.toArray.map (M i)
  ((fun l => col[ix l]?.getD 0),(fun k => row[iy k]?.getD 0))

def directPrepare (fresh : List J) (M : Matrix I J F) :
    List I → List (Term I J F) → Option (List (Term I J F) × PivotLog I J) × ℕ
  | [],us => (some (us,PivotLog.empty),0)
  | i :: is,us =>
    let B := read M us
    let z := seek (B i) fresh
    match z.1 with
    | none => (none,z.2*(us.length+1))
    | some j =>
      let out := directPrepare fresh M is (us ++ [directCapture xs ys ix iy B i j])
      (out.1.map (fun t => (t.1,PivotLog.set i j t.2)),
        out.2+(z.2+1+xs.length+ys.length)*(us.length+1))

def directFlush (M : Matrix I J F) (ts : List (Term I J F)) : Matrix I J F × ℕ :=
  if ts.isEmpty then (M,0)
  else
    let u : Buffer.Ticket I J F := ⟨fun j i => M i j,ts⟩
    let D := u.eager xs ys seed hq
    let rows := xs.toArray
    let cols := ys.toArray
    let cells : UnitBatch.Dense.Grid F xs.length ys.length := UnitBatch.Dense.grid fun i j =>
      M (rows[i.val]'(by simp [rows])) (cols[j.val]'(by simp [cols])) + D.value i j
    (Matrix.of (fun i j =>
      if hi : ix i < xs.length then
        if hj : iy j < ys.length then UnitBatch.Dense.mat cells ⟨_,hi⟩ ⟨_,hj⟩
        else 0
      else 0),D.work)

def directChunk (fresh : List J) (rs : List I) (M : Matrix I J F) :
    Option (Matrix I J F × PivotLog I J) × ℕ × ℕ :=
  let z := directPrepare xs ys ix iy fresh M rs []
  match z.1 with
  | none => (none,z.2,0)
  | some (ts,src) =>
    let a := directFlush seed hq xs ys ix iy M ts
    (some (a.1,src),z.2,a.2)

def directPanels (b : ℕ) (fresh : List J) :
    ℕ → List I → Matrix I J F → Option (Matrix I J F × PivotLog I J) × ℕ × ℕ
  | 0,_,M => (some (M,PivotLog.empty),0,0)
  | k+1,rs,M =>
    let a := directChunk seed hq xs ys ix iy fresh (rs.take b) M
    match a.1 with
    | none => (none,a.2)
    | some z =>
      let tail := directPanels b fresh k (rs.drop b) z.1
      (tail.1.map (fun y => (y.1,PivotLog.or z.2 y.2)),a.2.1+tail.2.1,a.2.2+tail.2.2)

variable [DecidableEq J]

private theorem directPrepare_eq (fresh : List J) (M : Matrix I J F)
    (rs : List I) (us : List (Term I J F)) :
    Matches (6*rs.length+1)
      (directPrepare xs ys (fun i => xs.idxOf i) (fun j => ys.idxOf j) fresh M rs us)
      (prepareFrom xs ys fresh M rs us) := by
  induction rs generalizing us with
  | nil => exact .some _ .empty _ le_rfl
  | cons i is ih =>
    simp only [directPrepare,prepareFrom,List.length_cons]
    cases (seek (read M us i) fresh).1 with
    | none => exact .none _
    | some j =>
      dsimp only
      have step := ih (us ++ [capture xs ys (read M us) i j])
      have hc : directCapture xs ys (fun i => xs.idxOf i) (fun j => ys.idxOf j) =
          (capture xs ys : Matrix I J F → I → J → Term I J F) := rfl
      rw [hc]
      generalize directPrepare xs ys _ _ fresh M is (us ++ [capture xs ys (read M us) i j]) = a at step ⊢
      generalize prepareFrom xs ys fresh M is (us ++ [capture xs ys (read M us) i j]) = c at step ⊢
      cases step with
      | none => exact .none _
      | some x l bill le =>
        simp only [Option.map_some,← PivotLog.set_eq]
        exact .some _ _ _ (by simp only [PivotLog.mass]; omega)

private theorem directChunk_eq (fresh : List J) (rs : List I) (M : Matrix I J F) :
    Matches (6*rs.length+1)
      (directChunk seed hq xs ys (fun i => xs.idxOf i) (fun j => ys.idxOf j) fresh rs M)
      (chunk seed hq xs ys fresh rs M) := by
  simp only [directChunk,chunk]
  have step := directPrepare_eq xs ys fresh M rs []
  generalize directPrepare xs ys _ _ fresh M rs [] = a at step ⊢
  generalize prepareFrom xs ys fresh M rs [] = c at step ⊢
  cases step with
  | none => exact .none _
  | some x l bill le => exact .some _ l _ le

private theorem directPanels_eq (b : ℕ) (fresh : List J) (k : ℕ) (rs : List I) (M : Matrix I J F) :
    Matches (6*rs.length+3*k+1)
      (directPanels seed hq xs ys (fun i => xs.idxOf i) (fun j => ys.idxOf j) b fresh k rs M)
      (panels seed hq xs ys b fresh k rs M) := by
  induction k generalizing rs M with
  | zero => exact .some _ .empty _ (by simp [PivotLog.mass])
  | succ k ih =>
    simp only [directPanels,panels]
    have step := directChunk_eq seed hq xs ys fresh (rs.take b) M
    generalize directChunk seed hq xs ys _ _ fresh (rs.take b) M = a at step ⊢
    generalize chunk seed hq xs ys fresh (rs.take b) M = c at step ⊢
    cases step with
    | none => exact .none _
    | some x l bill le =>
      dsimp only
      have more := ih (rs.drop b) x
      generalize directPanels seed hq xs ys _ _ b fresh k (rs.drop b) x = a at more ⊢
      generalize panels seed hq xs ys b fresh k (rs.drop b) x = c at more ⊢
      cases more with
      | none => exact .none _
      | some y u cost bound =>
        exact .some _ (.or l u) _ (by
          simp only [List.length_take,List.length_drop,PivotLog.mass] at le bound ⊢
          omega)

variable {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

def indexedPanels (xs : List (Index s Z)) (ys : List (Fin n × Bool)) (b : ℕ)
    (fresh : List (Fin n × Bool)) (k : ℕ) (rs : List (Index s Z))
    (M : Matrix (Index s Z) (Fin n × Bool) F) :
    (Option (Output (Index s Z) (Fin n × Bool) F) × ℕ × ℕ) × ℕ :=
  let a := makeIndex rowKey xs
  let c := makeIndex colKey ys
  let z := directPanels seed hq xs ys a.1 c.1 b fresh k rs M
  match z.1 with
  | none => ((none,z.2),a.2+c.2)
  | some (N,src) =>
    let t := gather xs a.1 src
    ((some (N,t.1),z.2),a.2+c.2+t.2)

theorem indexedPanels_spec (xs : List (Index s Z)) (ys : List (Fin n × Bool)) (b : ℕ)
    (fresh : List (Fin n × Bool)) (k : ℕ) (rs : List (Index s Z))
    (M : Matrix (Index s Z) (Fin n × Bool) F) (hx : ∀ i, i ∈ xs) :
    let z := indexedPanels seed hq xs ys b fresh k rs M
    z.1 = panels seed hq xs ys b fresh k rs M ∧
      z.2 ≤ 3*(4*n+r)+12*(xs.length+ys.length)+4 + xs.length*(12+6*rs.length+3*k)+1 := by
  have a := makeIndex_spec _ rowKey_injective xs
  have c := makeIndex_spec _ colKey_injective ys
  simp only [indexedPanels,a.1,c.1,a.2,c.2]
  have step := directPanels_eq seed hq xs ys b fresh k rs M
  generalize directPanels seed hq xs ys _ _ b fresh k rs M = aa at step ⊢
  generalize panels seed hq xs ys b fresh k rs M = cc at step ⊢
  cases step with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some N l bill le =>
    have h := gather_spec xs l hx
    have cap := h.2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left xs.length (show l.mass+11 ≤ 12+6*rs.length+3*k by omega)) 1)
    simp only [h.1,true_and]
    omega

end UMP.Panels.Exec.Buffering

