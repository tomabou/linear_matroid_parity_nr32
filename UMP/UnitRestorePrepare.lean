import UMP.CostLongPanels

/-! # Scalar preparation of a dictionary panel

At the call site rows are either one singleton ID or a pair ID and
an endpoint. Columns are pair IDs with a bit. All inverse positions are
dense vectors from `makeIndex`. A lookup includes tag/endpoint tests,
index arithmetic, inverse-position reads, both bounds checks and scalar
reads. No lookup on the hot path runs `idxOf`.
-/

namespace UMP.UnitRestore
open Panels.Exec Panels.Exec.Buffering Root.UnitStep.Stack
variable {I J F : Type} [Field F]

/-- Two factor references and their two indexed probes, two arithmetic
operations, a node test and a next pointer. Probe budgets include the
bounded key arithmetic, inverse lookup, guard and stored scalar. -/
def dot (i : I) (j : J) : List (Term I J F) → F × ℕ
  | [] => (0,2)
  | f::fs =>
    let d := dot i j fs
    (f.1 i*f.2 j+d.1,d.2+(2+12+12+2+2))

def probe (M : Matrix I J F) (us : List (Term I J F)) (i : I) (j : J) : F × ℕ :=
  let d := dot i j us
  (M i j+d.1, 19+d.2+1)

theorem probe_spec (M : Matrix I J F) (us : List (Term I J F)) (i : I) (j : J) :
    (probe M us i j).1 = Buffering.read M us i j ∧
      (probe M us i j).2 ≤ 32*(us.length+1) := by
  have aux : (dot i j us).1 = Buffer.correction us j i ∧
      (dot i j us).2 = 2+30*us.length := by
    induction us with
    | nil => simp [dot,Buffer.correction]
    | cons f l ih =>
      simp only [dot,ih.1,ih.2,Buffer.correction,List.map_cons,List.sum_cons,List.length_cons]
      exact ⟨trivial,by omega⟩
  simp only [probe,aux.1,aux.2]
  exact ⟨rfl,by omega⟩

variable [DecidableEq F]

/-- The failed end test costs one even with an empty fresh list. A visited
column pays the tag test, both key fields, the zero test, the branch and
either advancement or returning the payload. -/
def find (M : Matrix I J F) (us : List (Term I J F)) (i : I) :
    List J → Option J × ℕ
  | [] => (none,1)
  | j::js =>
    let w := probe M us i j
    if w.1 != 0 then (some j,w.2+7)
    else
      let z := find M us i js
      (z.1,w.2+6+z.2)

theorem find_spec (M : Matrix I J F) (us : List (Term I J F)) (i : I) (js : List J) :
    let z := find M us i js
    let t := seek (Buffering.read M us i) js
    z.1 = t.1 ∧ z.2 ≤ 1+40*(t.2*(us.length+1)) := by
  induction js with
  | nil => simp [find,seek]
  | cons j js ih =>
    obtain ⟨e,h⟩ := probe_spec M us i j
    dsimp only at ih ⊢
    rw [find,seek]
    simp only [e]
    cases he : (Buffering.read M us i j != 0) with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ⟨ih.1,by rw [Nat.add_mul]; omega⟩
    | true =>
      simp only [↓reduceIte,one_mul]
      exact ⟨trivial,by omega⟩

/-- Traverse an index list, write all cells and transfer to a scalar array.
The control and reference accesses cost at most twelve per element. -/
private def scan (p : I → F × ℕ) : List I → List F × ℕ
  | [] => ([],3)
  | i::is =>
    let y := p i
    let z := scan p is
    (y.1::z.1,y.2+12+z.2)

omit [Field F] [DecidableEq F] in
private theorem scan_spec (p : I → F × ℕ) (f : I → F) (l : List I) (d : ℕ)
    (hp : ∀ i, (p i).1 = f i ∧ (p i).2 ≤ d) :
    (scan p l).1.toArray = l.toArray.map f ∧
      (scan p l).2 ≤ 3+l.length*(d+12) := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    constructor
    · have he : (scan p l).1 = l.map f := by
        simpa using congrArg Array.toList ih.1
      simp [scan,(hp i).1,he]
    · simp only [scan,List.length_cons,Nat.succ_mul]
      have := (hp i).2
      omega

variable [DecidableEq I] (xs : List I) (ys : List J) (ix : I → ℕ) (iy : J → ℕ)

/-- The column loop evaluates its scalar even for the distinguished row.
The identifier equality takes up to three comparisons. Both loops see
the same pre-pivot table. -/
def pin (M : Matrix I J F) (us : List (Term I J F)) (i : I) (j : J) :
    Term I J F × ℕ :=
  let p := probe M us i j
  let a := p.1⁻¹
  let c := scan (fun x =>
    let v := probe M us x j
    ((if x = i then a-1 else -(v.1*a)),v.2+6)) xs
  let d := scan (probe M us i) ys
  let u := c.1.toArray
  let v := d.1.toArray
  (((fun x => u[ix x]?.getD 0),(fun y => v[iy y]?.getD 0)),p.2+1+c.2+d.2+2)

omit [DecidableEq F] in
theorem pin_spec (M : Matrix I J F) (us : List (Term I J F)) (i : I) (j : J) :
    let z := pin xs ys ix iy M us i j
    z.1 = directCapture xs ys ix iy (Buffering.read M us) i j ∧
      z.2 ≤ 64*((1+xs.length+ys.length)*(us.length+1)) := by
  let a := (Buffering.read M us i j)⁻¹
  obtain ⟨e,h⟩ := probe_spec M us i j
  obtain ⟨ec,hc⟩ := scan_spec
    (fun x => ((if x = i then a-1 else -((probe M us x j).1*a)),(probe M us x j).2+6))
    (fun x => if x = i then a-1 else -(Buffering.read M us x j * a)) xs
    (32*(us.length+1)+6) (by
      intro x
      obtain ⟨eq,hx⟩ := probe_spec M us x j
      exact ⟨by rw [eq],Nat.add_le_add_right hx _⟩)
  obtain ⟨ed,hd⟩ := scan_spec (probe M us i) (Buffering.read M us i) ys
    (32*(us.length+1)) (probe_spec M us i)
  unfold a at ec hc
  simp only [pin,e,ec,ed,directCapture]
  constructor
  · trivial
  · linarith only [h,hc,hd,Nat.zero_le us.length,Nat.zero_le xs.length,Nat.zero_le ys.length,
      Nat.zero_le (xs.length*us.length),Nat.zero_le (ys.length*us.length)]

/-- Append without assuming constant-time concatenation. -/
private def addLast (u : Term I J F) : List (Term I J F) → List (Term I J F) × ℕ
  | [] => ([u],4)
  | t::ts =>
    let z := addLast u ts
    (t::z.1,7+z.2)

omit [Field F] [DecidableEq F] [DecidableEq I] in
private theorem addLast_eq (u : Term I J F) (ts : List (Term I J F)) :
    (addLast u ts).1 = ts ++ [u] ∧ (addLast u ts).2 = 4+7*ts.length := by
  induction ts with
  | nil => simp [addLast]
  | cons t ts ih => simp [addLast,ih.1,ih.2]; omega

def prepare (fresh : List J) (M : Matrix I J F) :
    List I → List (Term I J F) → Option (List (Term I J F) × PivotLog I J) × ℕ
  | [],us => (some (us,.empty),3)
  | i::is,us =>
    let z := find M us i fresh
    match z.1 with
    | none => (none,z.2+7)
    | some j =>
      let a := pin xs ys ix iy M us i j
      let l := addLast a.1 us
      let t := prepare fresh M is l.1
      (t.1.map (fun x => (x.1,PivotLog.set i j x.2)),t.2+z.2+a.2+l.2+15)

theorem prepare_spec (fresh : List J) (M : Matrix I J F)
    (rs : List I) (us : List (Term I J F)) :
    let z := prepare xs ys ix iy fresh M rs us
    let t := directPrepare xs ys ix iy fresh M rs us
    z.1 = t.1 ∧ z.2 ≤ 8+96*t.2 := by
  induction rs generalizing us with
  | nil => simp [prepare,directPrepare]
  | cons i is ih =>
    obtain ⟨ef,hf⟩ := find_spec M us i fresh
    dsimp only
    rw [prepare,directPrepare]
    dsimp only
    rw [ef]
    cases he : (seek (Buffering.read M us i) fresh).1 with
    | none =>
      dsimp only
      exact ⟨rfl,by omega⟩
    | some j =>
      obtain ⟨ea,ha⟩ := pin_spec xs ys ix iy M us i j
      have hh := ih (us ++ [directCapture xs ys ix iy (Buffering.read M us) i j])
      simp only [ea,(addLast_eq _ _).1,(addLast_eq _ _).2,hh.1]
      refine ⟨trivial,?_⟩
      linarith only [hf,ha,hh.2,Nat.zero_le us.length,
        Nat.zero_le ((seek (Buffering.read M us i) fresh).2*(us.length+1)),
        Nat.zero_le (xs.length*(us.length+1)),Nat.zero_le (ys.length*(us.length+1))]

end UMP.UnitRestore
