import UMP.HIOnlineStep
import UMP.HIUndoWrite

/-! # The scalar programs behind a search edit and an undo edit

The lane and the membership mask are inputs to this numerical kernel.
Building either input is outside this bound. The old table remains
read-only until all values have been staged. An inverse includes a
zero test, so the scalar program is total even off the search invariant.
-/

namespace UMP.HI.Reverse.Heads.Cells
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]

inductive Expr (V : Type) where
  | read : V → V → Expr V
  | inv : Expr V → Expr V
  | neg : Expr V → Expr V
  | mul : Expr V → Expr V → Expr V
  | sub : Expr V → Expr V → Expr V
  | masked : V → Bool → Expr V → Expr V
  | branch : V → V → Expr V → Expr V → Expr V

def reciprocal (a : F) : F × ℕ := if a = 0 then (0,1) else (1/a,2)

theorem reciprocal_spec (a : F) :
    (reciprocal a).1 = a⁻¹ ∧ (reciprocal a).2 ≤ 2 := by
  unfold reciprocal
  split <;> simp_all

def Expr.run (A : V → V → F) (mask : V → Bool) : Expr V → F × ℕ
  | .read x y => (A x y,1)
  | .inv e =>
    let a := e.run A mask
    let b := reciprocal a.1
    (b.1,a.2+b.2)
  | .neg e =>
    let a := e.run A mask
    (-a.1,a.2+1)
  | .mul e f =>
    let a := e.run A mask
    let b := f.run A mask
    (a.1*b.1,a.2+b.2+1)
  | .sub e f =>
    let a := e.run A mask
    let b := f.run A mask
    (a.1-b.1,a.2+b.2+1)
  | .masked x b e =>
    if mask x = b then
      let a := e.run A mask
      (a.1,a.2+2)
    else (0,2)
  | .branch x y e f =>
    let a := if x = y then e.run A mask else f.run A mask
    (a.1,a.2+1)

open Expr
def insertAt (d : Step2 V) (x y : V) : Expr V :=
  let p := d.copy
  let u := inv (read p.row p.col)
  let c := masked x (!p.tipRow) (read x p.col)
  let r := masked y p.tipRow (read p.row y)
  branch x d.pivot.row (branch y d.pivot.col u (mul u r))
    (branch y d.pivot.col (neg (mul c u)) (sub (read x y) (mul (mul c u) r)))

def removeAt (d : Step2 V) (x y : V) : Expr V :=
  let p := d.pivot
  sub (read x y) (mul (mul (read x p.col) (inv (read p.row p.col))) (read p.row y))

theorem insertAt_spec (A : V → V → F) (d : Step2 V) (x y : V) :
    let z := (insertAt d x y).run A d.inside
    z.1 = d.after A x y ∧ z.2 ≤ 15 := by
  have hi := reciprocal_spec (A d.copy.row d.copy.col)
  by_cases hx : x = d.pivot.row <;> by_cases hy : y = d.pivot.col <;>
    simp [insertAt,Expr.run,hx,hy,Step2.after,Frozen.Insertion.update,
      Frozen.Insertion.insert,Frozen.Insertion.copiedRow,Frozen.Insertion.copiedColumn,
      hi.1,show d.copy.inCol = d.inside from rfl,show d.copy.inRow = d.inside from rfl] <;>
    (try split_ifs) <;> (try simp_all) <;> omega

theorem removeAt_spec (A : V → V → F) (d : Step2 V) (x y : V) :
    let z := (removeAt d x y).run A d.inside
    z.1 = d.pivot.eliminate A x y ∧ z.2 ≤ 9 := by
  have hi := reciprocal_spec (A d.pivot.row d.pivot.col)
  simp only [removeAt,Expr.run,Frozen.Pivot.eliminate,hi.1,true_and]
  omega

/-- The test reads one mask bit and both directed entries. The remaining
operations are two zero tests, complement, disjunction and conjunction. -/
def accepts (A : V → V → F) (d : Step2 V) (x : V) : Bool × ℕ :=
  let bit := (d.inside x,1)
  let f := (A d.g x != 0,1+1)
  let r := (A x d.g != 0,1+1)
  (!bit.1 && (f.1 || r.1),bit.2+f.2+r.2+1+1+1)

/-- Loop end, index read and increment; one append if accepted. -/
def scan (A : V → V → F) (d : Step2 V) : List V → List V × ℕ
  | [] => ([],1)
  | x :: xs =>
    let t := accepts A d x
    let l := scan A d xs
    if t.1 then (x :: l.1,l.2+t.2+4) else (l.1,l.2+t.2+3)

omit [DecidableEq V] in
theorem scan_spec (A : V → V → F) (d : Step2 V) (xs : List V) :
    let z := scan A d xs
    z.1 = xs.filter (fun x => !d.inside x && edge A d.g x) ∧ z.2 ≤ 12*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,le⟩ := ih
    simp only [scan,accepts,List.filter_cons,List.length_cons,edge,eq]
    split <;> exact ⟨rfl,by omega⟩

/-- Each iteration reads a lane name, tests the side bit, writes six
indices and performs the loop test and increment. -/
def targets (d : Step2 V) (b : V) : List V → List (V × V) × ℕ
  | [] => ([],1)
  | x :: xs =>
    let l := targets d b xs
    let head := if d.tipRow then [(x,d.bud),(x,d.g),(x,b)] else [(d.bud,x),(d.g,x),(b,x)]
    (head ++ l.1,l.2+1+1+6+2)

omit [DecidableEq V] in
theorem targets_spec (d : Step2 V) (b : V) (xs : List V) :
    let z := targets d b (d.tip :: xs)
    z.1 = d.lines b xs ∧ z.2 = 10*(xs.length+1)+1 := by
  have aux (l : List V) :
      let z := targets d b l
      z.1 = l.flatMap (fun x =>
        if d.tipRow then [(x,d.bud),(x,d.g),(x,b)] else [(d.bud,x),(d.g,x),(b,x)]) ∧
        z.2 = 10*l.length + 1 := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih =>
      obtain ⟨eq,fee⟩ := ih
      simp only [targets,List.flatMap_cons,List.length_cons,eq,fee]
      exact ⟨True.intro,by omega⟩
  exact aux (d.tip :: xs)

/-- Two index reads and three stores (row, column, value) per edit, plus
loop control. All reads from A use the old table, even on repeat names. -/
def stage (A : V → V → F) (d : Step2 V) (back : Bool) :
    List (V × V) → List ((V × V) × F) × ℕ
  | [] => ([],1)
  | (x,y) :: ps =>
    let v := (if back then removeAt d x y else insertAt d x y).run A d.inside
    let z := stage A d back ps
    (((x,y),v.1)::z.1,z.2+v.2+1+2+3+2)

theorem stage_spec (A : V → V → F) (d : Step2 V) (back : Bool) (ps : List (V × V)) :
    let z := stage A d back ps
    z.1 = ps.map (fun p => (p,if back then d.pivot.eliminate A p.1 p.2 else d.after A p.1 p.2)) ∧
      z.2 ≤ 23*ps.length + 1 := by
  induction ps with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨eq,le⟩ := ih
    obtain ⟨a,ha⟩ := insertAt_spec A d x y
    obtain ⟨b,hb⟩ := removeAt_spec A d x y
    cases back <;> simp only [stage,eq,List.map_cons,List.length_cons,Bool.false_eq_true,
      ite_true,ite_false,a,b] <;> exact ⟨True.intro,by omega⟩

/-- Commit now reads three scalars and writes one cell. The functional
update describes the new array, not a delayed linked list of overrides. -/
def store (B : V × V → F) : List ((V × V) × F) → (V × V → F) × ℕ
  | [] => (B,1)
  | e :: es =>
    let z := store (Function.update B e.1 e.2) es
    (z.1,z.2+3+1+2)

omit [Field F] [DecidableEq F] in
theorem store_spec (B : V × V → F) (es : List ((V × V) × F)) :
    let z := store B es
    z.1 = es.foldl (fun b e => Function.update b e.1 e.2) B ∧ z.2 = 6*es.length+1 := by
  induction es generalizing B with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨eq,fee⟩ := ih (Function.update B e.1 e.2)
    simp only [store,eq,fee,List.foldl_cons,List.length_cons]
    exact ⟨True.intro,by omega⟩


def kernel (A : V → V → F) (d : Step2 V) (b : V) (back : Bool) (xs : List V) :
    (V → V → F) × ℕ :=
  let ps := targets d b (d.tip :: xs)
  let vals := stage A d back ps.1
  let z := store (Function.uncurry A) vals.1
  (fun x y => z.1 (x,y),ps.2+vals.2+z.2)

theorem kernel_spec (A : V → V → F) (d : Step2 V) (b : V) (back : Bool) (xs : List V) :
    let z := kernel A d b back xs
    let targets := d.lines b xs
    z.1 = Step2.commit A (targets.map (fun p =>
      (p,if back then d.pivot.eliminate A p.1 p.2 else d.after A p.1 p.2))) ∧
      z.2 ≤ 34*targets.length := by
  obtain ⟨ps,lp⟩ := targets_spec d b xs
  obtain ⟨eq,fee⟩ := stage_spec A d back (d.lines b xs)
  obtain ⟨same,last⟩ := store_spec (Function.uncurry A) (stage A d back (d.lines b xs)).1
  dsimp only [kernel]
  rw [ps,same,last,eq,List.length_map,lp]
  refine ⟨rfl,?_⟩
  have := d.lines_length b xs
  omega

def applyForward (A : V → V → F) (d : Step2 V) (b : V) (lane : List V) :
    (V → V → F) × ℕ :=
  let xs := scan A d lane
  let z := kernel A d b false xs.1
  (z.1,xs.2+z.2)

theorem applyForward_spec (A : V → V → F) (d : Step2 V) (b : V) (lane : List V) :
    let es := d.liveEdits A b lane
    let z := applyForward A d b lane
    z.1 = Step2.commit A es ∧ z.2 ≤ 12*lane.length + 35*es.length := by
  obtain ⟨same,work⟩ := scan_spec A d lane
  let xs := lane.filter (fun x => !d.inside x && edge A d.g x)
  obtain ⟨eq,fee⟩ := kernel_spec A d b false xs
  dsimp only [applyForward,Step2.liveEdits,Step2.edits]
  rw [same,eq,List.length_map]
  refine ⟨rfl,?_⟩
  have := d.lines_length b xs
  unfold xs at fee this
  omega

/-- Exact table and the increment to the same two counters returned by
the online guarded callback. Outside this kernel the state update also
has to supply the lane, the two names and the membership bits. -/
theorem advance_spec (z : Online.Input V F × Online.Work V)
    (t : State V F) (d : Step2 V) (b : V) :
    let a := Online.advance z t d b
    let lane := if d.tipRow then z.2.1.1 else z.2.1.2
    let p := applyForward z.1.1.1.A d b lane
    p.1 = a.1.1.1.A ∧
      p.2 + (12*z.2.2.1 + 35*z.2.2.2) ≤ 12*a.2.2.1 + 35*a.2.2.2 := by
  obtain ⟨eq,fee⟩ := applyForward_spec z.1.1.1.A d b (if d.tipRow then z.2.1.1 else z.2.1.2)
  dsimp only [Online.advance]
  exact ⟨eq,by omega⟩

theorem undo_spec (A : V → V → F) (d : Step2 V) (b : V) (xs : List V) :
    let z := kernel A d b true xs
    z.1 = (undoStep A d b xs).1 ∧ z.2 ≤ 34*(undoStep A d b xs).2 := by
  obtain ⟨eq,fee⟩ := kernel_spec A d b true xs
  simp only [undoStep,List.length_map]
  exact ⟨eq,fee⟩

end UMP.HI.Reverse.Heads.Cells
