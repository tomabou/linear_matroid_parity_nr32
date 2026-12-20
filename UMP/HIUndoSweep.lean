import UMP.HIUndoWrite
import UMP.HIUndoLanes

/-! # A reverse numerical pass on the recorded pairs

The pass skips a retained pair entirely. For a deletion it reads the
endpoints from the log and scans the chosen lane and one bucket.
The counters count each candidate, including the retiring tip,
and all assignments including duplicate or zero values. -/

namespace UMP.HI.Reverse.Heads
open Config Frozen

variable {V F : Type} [DecidableEq V] [Field F] (ax : Lanes V)
    (index : V → List V) (drop : Pivot V → Bool)

def undoAxis (d : Step2 V) : List V :=
  (if d.tipRow then ax.1 else ax.2) ++ index d.bud

def undoSweep (A : V → V → F) : List (Step2 V × V) → (V → V → F) × ℕ × ℕ
  | [] => (A,0,0)
  | (d,b) :: es =>
    if drop d.pivot then
      let xs := undoAxis ax index d
      let edit := undoStep A d b xs
      let rest := undoSweep edit.1 es
      (rest.1,xs.length+1+rest.2.1,edit.2+rest.2.2)
    else undoSweep A es

omit [DecidableEq V] in
def toSteps (es : List (Step2 V × V)) := (es.map Prod.fst).map Step2.pivot

omit [DecidableEq V] in
private theorem run_succ (A : V → V → F) (l : List (Pivot V)) (p : Pivot V) :
    Pivot.run A (l ++ [p]) = p.eliminate (Pivot.run A l) := by
  induction l generalizing A with
  | nil => rfl
  | cons q l ih => exact ih (q.eliminate A)

theorem undoSweep_eq (A : V → V → F) (es : List (Step2 V × V)) (l : List (Pivot V))
    (ok : ∀ p d b q, (d,b) ∈ es →
      l ++ (toSteps es).filter drop = p ++ d.pivot :: q →
      let B := Pivot.run A p
      undoStep B d b (undoAxis ax index d) =
        (d.pivot.eliminate B,3*((undoAxis ax index d).length+1))) :
    (undoSweep ax index drop (Pivot.run A l) es).1 =
      Pivot.run A (l ++ (toSteps es).filter drop) := by
  induction es generalizing l with
  | nil => simp [toSteps,undoSweep]
  | cons hd es ih =>
    obtain ⟨d,b⟩ := hd
    have eq : toSteps ((d,b) :: es) = d.pivot :: toSteps es := rfl
    rw [undoSweep,eq,List.filter_cons]
    split
    · next h =>
      have step := ok l d b ((toSteps es).filter drop) List.mem_cons_self
        (by rw [eq,List.filter_cons,ite_eq_left h])
      dsimp only
      rw [step,←run_succ,ih (l ++ [d.pivot])]
      · simp
      · intro p u z q m e
        exact ok p u z q (List.mem_cons_of_mem _ m) (by
          rw [eq,List.filter_cons,ite_eq_left h]; simpa using e)
    · next h =>
      exact ih l (fun p u z q m e => ok p u z q (List.mem_cons_of_mem _ m)
        (by rw [eq,List.filter_cons,ite_eq_right h]; exact e))

theorem undoSweep_work (A : V → V → F) (es : List (Step2 V × V))
    {n r : ℕ} (rows : ax.1.length ≤ 2*r) (cols : ax.2.length ≤ 4*n)
    (size : ∀ v, (index v).length ≤ r+2) (hr : 0 < r) (dim : r ≤ 2*n) :
    let z := undoSweep ax index drop A es
    z.2.1 ≤ 6*r*sideCount false (toSteps es) + 9*n*sideCount true (toSteps es) ∧
    z.2.2 = 3*z.2.1 := by
  induction es generalizing A with
  | nil => simp [undoSweep,toSteps,sideCount]
  | cons hd es ih =>
    obtain ⟨d,b⟩ := hd
    have eq : toSteps ((d,b) :: es) = d.pivot :: toSteps es := rfl
    have e : d.pivot.tipRow = d.tipRow := rfl
    have sz := size d.bud
    dsimp only [undoSweep]
    rw [eq]
    split
    · let m := undoStep A d b (undoAxis ax index d)
      obtain ⟨lim,count⟩ := ih m.1
      have len : m.2 = 3*((undoAxis ax index d).length+1) := by
        simp only [m,undoStep,List.length_map,Step2.lines_length]
      dsimp only
      refine ⟨?_,by rw [count,len]; ring⟩
      refine (Nat.add_le_add_left lim _).trans ?_
      simp only [sideCount,e,Nat.mul_add,undoAxis,List.length_append]
      cases d.tipRow <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
        Bool.true_eq_false,ite_true,ite_false,Nat.mul_one,Nat.mul_zero] <;> omega
    · obtain ⟨lim,count⟩ := ih A
      refine ⟨?_,count⟩
      simp only [sideCount,Nat.mul_add]
      omega

end UMP.HI.Reverse.Heads
