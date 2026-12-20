import UMP.ThreePanelSweep

/-! # Eagerly capture the two pivot rows and columns of each panel -/
namespace UMP.Dictionary.Three.Batch.Dense
open Root Root.UnitStep.Stack

variable {F J R : Type} [Field F] [DecidableEq J] [DecidableEq R]

structure Saved (J R F : Type) where
  cols : List (R × (F × F))
  rows : List (J × (F × F))

def take (xs : List R) (ys : List J) (A : J → R → F) (i j : J) (e f : R) : Saved J R F :=
  ⟨xs.map (fun r => (r,A i r,A j r)),ys.map (fun t => (t,A t e,A t f))⟩

def get {X Y : Type} [DecidableEq X] (l : List (X × Y)) (f : X → Y) (x : X) : Y :=
  match l.lookup x with
  | some y => y
  | none => f x

theorem get_eq {X Y : Type} [DecidableEq X] (l : List X) (f : X → Y) :
    get (l.map (fun x => (x,f x))) f = f := by
  funext i
  have eq := congrFun (cache_eq l f) i
  simp only [cache] at eq
  unfold get
  cases e : (l.map (fun x => (x,f x))).lookup i <;> simp [e] at eq ⊢
  exact eq

def read (b : Saved J R F) (A : J → R → F) (i j : J) (e f : R) (v : J) (x : R) : F :=
  let col := get b.cols fun r => (A i r,A j r)
  let c := fun r => (col r).1
  let d := fun r => (col r).2
  let z := get b.rows (fun t => (A t e,A t f)) v
  A v x - (minor2 c d x f / minor2 c d e f) * z.1 -
    (minor2 c d e x / minor2 c d e f) * z.2

theorem read_eq (xs : List R) (ys : List J) (A : J → R → F) (i j : J) (e f : R) :
    read (take xs ys A i j e f) A i j e f = Root.UnitStep.Stack.correct xs A i j e f := by
  funext v x
  simp only [read,take,get_eq,correct_eq,eliminate2]

variable [DecidableEq F] {n r : ℕ} (s : Selection n) (Z : Finset (Fin r))

def pairs : List (Old s) :=
  (centers s).flatMap (fun p => [p.1,p.2])

def device (F : Type) [Field F] [DecidableEq F] :
    Device (Old s) (State s Z) (Trail s Z) (Bank s Z F) :=
  { machine s Z F with
    commit := fun m i j p =>
      let (a,b) := p.1
      let (x,y) := p.2.1
      let d := take (unused s) (pairs s) m.1 i j a b
      let h := take (roots Z) (unused s) m.2.1 a b x y
      (read d m.1 i j a b,read h m.2.1 a b x y,Root.UnitStep.erase m.2.2 x y) }

theorem device_eq : device s Z F = machine s Z F := by
  simp only [device,read_eq]
  rfl

def pass (m : Bank s Z F) := phase (device s Z F) (centers s) m

theorem pass_eq (m : Bank s Z F) : pass s Z m = run s Z m := by
  rw [pass,device_eq,run]


variable {s Z}

/-- Retain each correction in the terminal block as a row and a column.
The full matrix is packed only when a block is finished. -/
def block (fresh : List (Fin n × Bool)) :
    List (Index s Z) → Data s Z F → Stored.Result s Z F
  | [],M => some (Stored.unpack (Stored.pack M),fun _ => none)
  | i :: is,M =>
    match fresh.find? (fun j => M i j != 0) with
    | none => none
    | some j =>
      let t := Panels.Exec.term M i j
      let rows := ((pairs s).map Sum.inl : List (Index s Z)) ++ (roots Z).map Sum.inr
      let cols := (List.finRange n).flatMap fun v => [(v,false),(v,true)]
      let a := rows.map fun i => (i,t.1 i)
      let b := cols.map fun j => (j,t.2 j)
      let N := Matrix.of fun k l => M k l + get a t.1 k * get b t.2 l
      (block fresh is N).map (fun z => (z.1,Function.update z.2 i (some j)))

theorem block_eq (fresh : List (Fin n × Bool)) (rs : List (Index s Z)) (M : Data s Z F) :
    block fresh rs M = Stored.partialRun fresh rs M := by
  induction rs generalizing M with
  | nil => simp [block,Stored.partialRun]
  | cons i is ih =>
    simp only [block,Stored.partialRun,get_eq,ih,Stored.correction,Stored.column_eq,Stored.row_eq]
    cases fresh.find? (fun j => M i j != 0) <;> rfl

def blocks (b : ℕ) (fresh : List (Fin n × Bool)) :
    ℕ → List (Index s Z) → Data s Z F → Stored.Result s Z F
  | 0,_,M => some (M,fun _ => none)
  | k+1,rs,M => (block fresh (rs.take b) M).bind fun z =>
      (blocks b fresh k (rs.drop b) z.1).map fun y => (y.1,Panels.Exec.join z.2 y.2)

theorem blocks_eq (b : ℕ) (fresh : List (Fin n × Bool)) (k : ℕ) (rs : List (Index s Z))
    (M : Data s Z F) : blocks b fresh k rs M = Stored.blocks b fresh k rs M := by
  induction k generalizing rs M with
  | zero => rfl
  | succ k ih => simp only [blocks,Stored.blocks,block_eq,ih]

def restore (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) : Data t W F :=
  let b := r.sqrt + 1
  let rs := Panels.Exec.rows s t Z W
  match blocks b (Panels.Exec.cols s t) ((rs.length + b - 1) / b) rs M with
  | none => 0
  | some (N,src) =>
    Matrix.of fun k j =>
      match Panels.Exec.locate src k with
      | none => 0
      | some i => N i j

theorem restore_eq (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) :
    restore s t Z W M = Stored.restore s t Z W M := by
  simp only [restore,Stored.restore,blocks_eq,Stored.column_eq,Stored.table_eq]
  cases Stored.blocks (r.sqrt + 1) (Panels.Exec.cols s t)
    (((Panels.Exec.rows s t Z W).length + (r.sqrt + 1) - 1) / (r.sqrt + 1))
    (Panels.Exec.rows s t Z W) M with
  | none => rfl
  | some p =>
    rcases p with ⟨N,src⟩
    ext k j
    simp only [Matrix.of_apply]
    cases Panels.Exec.locate src k <;> rfl

def packed (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) :
    Stored.Packed F t W :=
  let b := r.sqrt + 1
  let rs := Panels.Exec.rows s t Z W
  match blocks b (Panels.Exec.cols s t) ((rs.length + b - 1) / b) rs M with
  | none => Stored.pack 0
  | some (N,src) =>
    Stored.pack (Matrix.of fun k j =>
      match Panels.Exec.locate src k with
      | none => 0
      | some i => N i j)

theorem packed_eq (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) :
    packed s t Z W M = Stored.pack (restore s t Z W M) := by
  simp only [packed,restore]
  cases blocks (r.sqrt + 1) (Panels.Exec.cols s t)
    (((Panels.Exec.rows s t Z W).length + (r.sqrt + 1) - 1) / (r.sqrt + 1))
    (Panels.Exec.rows s t Z W) M with
  | none => rfl
  | some p =>
    rcases p with ⟨N,src⟩
    congr 1

def finish (M : Data s Z F) : Output F r n :=
  let z := pass s Z (startBank M)
  let w := z.pivots.foldl applyHit (s,Z)
  ⟨w.1,w.2,packed s w.1 Z w.2 M,z.pivots.length,z.visits⟩

theorem finish_eq (M : Data s Z F) : finish M = Batch.finish M := by
  rw [finish,pass_eq,Batch.finish]
  simp only [packed_eq,restore_eq]

end UMP.Dictionary.Three.Batch.Dense
