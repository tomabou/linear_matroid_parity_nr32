import UMP.RootSweepBuffer
import UMP.PanelsExecBatch

/-!
# A panel of basis exchanges with delayed numerical reads

Store the two factors of each pivot as arrays computed from the same
reader. A failed scan is charged at the current pending width. This is
a scalar access count, with no constant-time assumption for list indices.
-/
namespace UMP.Panels.Exec.Buffering
open Root.UnitStep.Stack
variable {I J F : Type} [Field F]

def read (M : Matrix I J F) (us : List (Term I J F)) : Matrix I J F :=
  Matrix.of fun i j => M i j + Buffer.correction us j i

theorem read_eq (M : Matrix I J F) (us : List (Term I J F)) :
    read M us = flush M us := by
  ext i j
  exact congrArg (fun x => M i j + x) (Buffer.correction_eq us j i).symm

variable [DecidableEq I] [DecidableEq J] (xs : List I) (ys : List J)

def capture (M : Matrix I J F) (i : I) (j : J) : Term I J F :=
  let a := (M i j)⁻¹
  let col := xs.toArray.map fun l => if l = i then a - 1 else -(M l j * a)
  let row := ys.toArray.map (M i)
  ((fun l => col[xs.idxOf l]?.getD 0),(fun k => row[ys.idxOf k]?.getD 0))

theorem capture_eq (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (M : Matrix I J F) (i : I) (j : J) : capture xs ys M i j = term M i j := by
  apply Prod.ext <;> funext l
  · simp [capture,term,List.getElem?_idxOf (hx l)]
  · simp [capture,term,List.getElem?_idxOf (hy l)]

omit [DecidableEq J] in
theorem change_eq (M : Matrix I J F) (us : List (Term I J F)) (i : I) (j : J) :
    read M (us ++ [term (read M us) i j]) = update (read M us) i j := by
  rw [← flush_nil (update _ i j),← flush_step]
  have app (u : Term I J F) : read M (us ++ [u]) = flush (read M us) [u] := by
    rw [← read_eq]
    ext x y
    simp [read,Buffer.correction,add_assoc]
  exact app _

variable [DecidableEq F]
def seek (f : J → F) : List J → Option J × ℕ
  | [] => (none,0)
  | j :: l =>
    if f j != 0 then (some j,1)
    else let z := seek f l
         (z.1,z.2+1)

omit [DecidableEq J] in
theorem seek_spec (f : J → F) (l : List J) :
    (seek f l).1 = l.find? (fun j => f j != 0) ∧ (seek f l).2 ≤ l.length := by
  induction l with
  | nil => simp [seek]
  | cons j l ih =>
    cases hf : (f j != 0) <;> simp [seek,hf,ih.1,ih.2]

def prepareFrom (fresh : List J) (M : Matrix I J F) :
    List I → List (Term I J F) → Option (List (Term I J F) × (I → Option J)) × ℕ
  | [],us => (some (us,fun _ => none),0)
  | i :: is,us =>
    let B := read M us
    let z := seek (B i) fresh
    match z.1 with
    | none => (none,z.2*(us.length+1))
    | some j =>
      let out := prepareFrom fresh M is (us ++ [capture xs ys B i j])
      (out.1.map (fun t => (t.1,Function.update t.2 i (some j))),
        out.2+(z.2+1+xs.length+ys.length)*(us.length+1))

theorem prepareFrom_eq (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (fresh : List J) (M : Matrix I J F) (rs : List I) (us : List (Term I J F)) :
    (prepareFrom xs ys fresh M rs us).1 =
      (prepare fresh rs (read M us)).map fun z => (us ++ z.1,z.2) := by
  induction rs generalizing us with
  | nil => simp [prepareFrom,prepare]
  | cons i is ih =>
    simp only [prepareFrom,prepare,(seek_spec _ _).1]
    cases fresh.find? (fun j => read M us i j != 0) with
    | none => rfl
    | some j =>
      simp only [capture_eq xs ys hx hy,ih,change_eq]
      cases prepare fresh is (update (read M us) i j) <;> simp

theorem from_zero (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (fresh : List J) (M : Matrix I J F) (rs : List I) :
    (prepareFrom xs ys fresh M rs []).1 = prepare fresh rs M := by
  rw [prepareFrom_eq xs ys hx hy]
  simp [read_eq]

theorem prepare_charge (fresh : List J) (M : Matrix I J F) (rs : List I)
    (us : List (Term I J F)) (b : ℕ) (h : us.length + rs.length ≤ b) :
    (prepareFrom xs ys fresh M rs us).2 ≤
      rs.length * ((fresh.length+1+xs.length+ys.length)*b) := by
  induction rs generalizing us with
  | nil => simp [prepareFrom]
  | cons i is ih =>
    rw [List.length_cons] at h ⊢
    rw [Nat.succ_mul,prepareFrom]
    have le := (seek_spec (read M us i) fresh).2
    dsimp only
    cases (seek (read M us i) fresh).1 with
    | none =>
      exact (Nat.mul_le_mul (show _ ≤ fresh.length+1+xs.length+ys.length from
        le.trans (by omega)) (show us.length+1 ≤ b by omega)).trans (Nat.le_add_left _ _)
    | some j =>
      exact Nat.add_le_add (ih _ (by simp; omega)) (Nat.mul_le_mul (by omega) (by omega))

end UMP.Panels.Exec.Buffering
