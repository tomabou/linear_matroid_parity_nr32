import UMP.DictionaryThreePhase

/-!
# Materializing dictionary updates

Within one panel, each elementary correction has a stored column and a
stored row. Thus a lookup in the partially updated table follows a single
chain of additions. At panel boundaries all entries are tabulated, and
the canonical order is restored with a stored relabeling.
-/

namespace UMP.Stored

open Finset Dictionary Dictionary.Three Panels.Exec

variable {F X : Type} {r n : ℕ} {s t : Selection n} {Z W : Finset (Fin r)}

def tab (g : Fin n → X) : Fin n → X :=
  let a := Vector.ofFn g
  a.get

@[simp] theorem tab_eq (g : Fin n → X) : tab g = g := by
  funext i
  simp [tab,Vector.get]
  rfl

def restrict (s : Finset (Fin n)) (f : ↥s → X) : ↥s → X :=
  let a := tab fun i => if h : i ∈ s then some (f ⟨i,h⟩) else none
  fun i => match a i.val with
    | some x => x
    | none => f i

@[simp] theorem restrict_eq (s : Finset (Fin n)) (f : ↥s → X) : restrict s f = f := by
  funext i
  simp [restrict]

def pairs (g : X × Bool → F) (x : X) := (g (x,false), g (x,true))

def row (f : Fin n × Bool → X) : Fin n × Bool → X :=
  let a := tab (pairs f)
  fun j => if j.2 then (a j.1).2 else (a j.1).1

@[simp] theorem row_eq (f : Fin n × Bool → X) : row f = f := by
  funext ⟨i,b⟩
  cases b <;> simp [row,pairs]

def column (f : Index s Z → X) : Index s Z → X :=
  let a := restrict s (pairs (f ∘ Sum.inl))
  let b := restrict Z (f ∘ Sum.inr)
  Sum.elim (fun j => if j.2 then (a j.1).2 else (a j.1).1) b

@[simp] theorem column_eq (f : Index s Z → X) : column f = f := by
  funext i
  cases i with
  | inl p => rcases p with ⟨j,b⟩; cases b <;> simp [column,pairs]
  | inr z => simp [column]

def table (M : Data s Z F) : Data s Z F :=
  Matrix.of (column (fun i => row (M i)))

@[simp] theorem table_eq (M : Data s Z F) : table M = M := by
  simp [table]
  rfl

variable [Field F]

/-- The pivot coefficient and the full row of the current partial
matrix are both evaluated once before building this correction. -/
def correction (M : Data s Z F) (i : Index s Z) (j : Fin n × Bool) : Data s Z F :=
  let t := term M i j
  let a := column t.1
  let b := row t.2
  Matrix.of fun k l => M k l + a k * b l

theorem correction_eq (M : Data s Z F) (i : Index s Z) (j : Fin n × Bool) :
    correction M i j = Panels.Exec.update M i j := by
  ext k l
  simp only [correction, column_eq, row_eq, Matrix.of_apply]
  by_cases h : k = i
  · subst k; simp [term,Panels.Exec.update,sub_mul]
  · simp [term,Panels.Exec.update,h,sub_eq_add_neg]

variable [DecidableEq F]

abbrev Result (s : Selection n) (Z : Finset (Fin r)) (F : Type) :=
  Option (Output (Index s Z) (Fin n × Bool) F)

def partialRun (fresh : List (Fin n × Bool)) : List (Index s Z) → Data s Z F → Result s Z F
  | [],M => some (table M, fun _ => none)
  | i :: is,M =>
    match fresh.find? (fun j => M i j != 0) with
    | none => none
    | some j => (partialRun fresh is (correction M i j)).map
        (fun z => (z.1,Function.update z.2 i (some j)))

theorem partialRun_eq (fresh : List (Fin n × Bool)) (rs : List (Index s Z)) (M : Data s Z F) :
    partialRun fresh rs M = Panels.Exec.run fresh rs M := by
  induction rs generalizing M with
  | nil => simp [partialRun,Panels.Exec.run]
  | cons i is ih =>
    simp only [partialRun,Panels.Exec.run,correction_eq,ih]
    cases fresh.find? (fun j => M i j != 0) <;> rfl

def blocks (b : ℕ) (fresh : List (Fin n × Bool)) :
    ℕ → List (Index s Z) → Data s Z F → Result s Z F
  | 0,_,M => some (M,fun _ => none)
  | k+1,rs,M => (partialRun fresh (rs.take b) M).bind fun z =>
      (blocks b fresh k (rs.drop b) z.1).map fun y => (y.1,Panels.Exec.join z.2 y.2)

theorem blocks_eq (b : ℕ) (fresh : List (Fin n × Bool)) (k : ℕ) (rs : List (Index s Z))
    (M : Data s Z F) : blocks b fresh k rs M = batches b fresh k rs M := by
  induction k generalizing rs M with
  | zero => rfl
  | succ k ih => simp only [blocks,batches,partialRun_eq,panel_eq,ih]

def restore (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) : Data t W F :=
  let b := r.sqrt + 1
  let rs := rows s t Z W
  match blocks b (cols s t) ((rs.length + b - 1) / b) rs M with
  | none => 0
  | some (N,src) =>
    let source := column (fun k : Index t W => locate src k)
    table (Matrix.of fun k j =>
      match source k with
      | none => 0
      | some i => N i j)

theorem restore_eq (s t : Selection n) (Z W : Finset (Fin r)) (M : Data s Z F) :
    restore s t Z W M = restoreOrdered s t Z W M := by
  simp only [restore,restoreOrdered,restoreBatched,batched,blocks_eq,column_eq,table_eq]
  cases batches (r.sqrt + 1) (cols s t)
    (((rows s t Z W).length + (r.sqrt + 1) - 1) / (r.sqrt + 1)) (rows s t Z W) M with
  | none => rfl
  | some p =>
    rcases p with ⟨N,src⟩
    ext k j
    simp only [Matrix.of_apply]
    cases locate src k <;> rfl

end UMP.Stored
