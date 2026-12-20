import UMP.StoredSweep
import UMP.DictionaryThreePhase

/-!
# Eager dictionary and singleton storage during execution

Passing vectors as recursive state prevents re-evaluating the construction
of a function-valued table at every row access. Only active rows contain
vectors. The restoration below deliberately materializes each scalar pivot,
so the equality theorem makes no claim of fast matrix multiplication.
-/

namespace UMP.Stored

open Finset Dictionary Dictionary.Three Panels.Exec

variable {F : Type} {r n : ℕ} {s t : Selection n} {Z W : Finset (Fin r)}

abbrev Line (F : Type) (n : ℕ) := Vector (F × F) n

structure Packed (F : Type) (s : Selection n) (Z : Finset (Fin r)) where
  pairs : Vector (Option (Line F n × Line F n)) n
  singles : Vector (Option (Line F n)) r

def line (f : Fin n × Bool → F) : Line F n :=
  Vector.ofFn fun j => (f (j,false),f (j,true))

def pack (M : Data s Z F) : Packed F s Z :=
  ⟨Vector.ofFn fun i =>
    if h : i ∈ s then some (line (M (.inl (⟨i,h⟩,false))),line (M (.inl (⟨i,h⟩,true))))
    else none,
   Vector.ofFn fun i => if h : i ∈ Z then some (line (M (.inr ⟨i,h⟩))) else none⟩

variable [Field F]

def unpack (T : Packed F s Z) : Data s Z F :=
  Matrix.of fun i j =>
    let row := match i with
      | .inl (x,b) => (T.pairs[x.val.val]).map (fun p : Line F n × Line F n => if b then p.2 else p.1)
      | .inr z => T.singles[z.val.val]
    match row with
    | none => 0
    | some a => if j.2 then a[j.1.val].2 else a[j.1.val].1

@[simp] theorem unpack_pack (M : Data s Z F) : unpack (pack M) = M := by
  ext i j
  rcases j with ⟨j,c⟩
  cases i with
  | inl p => rcases p with ⟨x,b⟩; cases b <;> cases c <;> simp [unpack,pack,line]
  | inr z => cases c <;> simp [unpack,pack,line]

variable [DecidableEq F]

def pivots (fresh : List (Fin n × Bool)) :
    List (Index s Z) → Packed F s Z → Option (Packed F s Z × (Index s Z → Option (Fin n × Bool)))
  | [],T => some (T, fun _ => none)
  | i :: is,T =>
    match fresh.find? (fun j => unpack T i j != 0) with
    | none => none
    | some j => (pivots fresh is (pack (Panels.Exec.update (unpack T) i j))).map
        (fun z => (z.1,Function.update z.2 i (some j)))

theorem pivots_eq (fresh : List (Fin n × Bool)) (rs : List (Index s Z)) (T : Packed F s Z) :
    (pivots fresh rs T).map (fun z => (unpack z.1,z.2)) = Panels.Exec.run fresh rs (unpack T) := by
  induction rs generalizing T with
  | nil => rfl
  | cons i is ih =>
    rw [pivots,Panels.Exec.run]
    cases fresh.find? (fun j => unpack T i j != 0) with
    | none => rfl
    | some j =>
      have he := ih (pack (Panels.Exec.update (unpack T) i j))
      rw [unpack_pack] at he
      simp only [← he]
      cases pivots fresh is (pack (Panels.Exec.update (unpack T) i j)) <;> rfl

def exchange (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) : Packed F t W :=
  let z := (pivots (cols s t) (rows s t Z W) T).map (fun u => (unpack u.1,u.2))
  pack (match z with
    | none => 0
    | some (N,src) => Matrix.of fun k j =>
      match locate src k with
      | none => 0
      | some i => N i j)

theorem exchange_eq (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    unpack (exchange t W T) = restoreOrdered s t Z W (unpack T) := by
  simp only [exchange,unpack_pack,pivots_eq,restoreOrdered,restoreBatched,batched_eq (Nat.succ_pos _)]
  cases Panels.Exec.run (cols s t) (rows s t Z W) (unpack T) with
  | none => rfl
  | some p =>
    rcases p with ⟨N,src⟩
    ext k j
    simp only [Matrix.of_apply]
    cases locate src k <;> rfl

def iterate : ℕ → (s : Selection n) → (Z : Finset (Fin r)) → Packed F s Z →
    List (Selection n) × Selection n
  | 0,s,_,_ => ([],s)
  | k+1,s,_,T =>
    match Three.next (unpack T) with
    | none => ([],s)
    | some (t,W) =>
      let tail := iterate k t W (exchange t W T)
      (t :: tail.1,tail.2)

theorem iterate_eq (k : ℕ) (s : Selection n) (Z : Finset (Fin r)) (T : Packed F s Z) :
    iterate k s Z T = Three.loop k s Z (unpack T) := by
  induction k generalizing s Z with
  | zero => rfl
  | succ k ih =>
    rw [iterate,Three.loop]
    cases Three.next (unpack T) with
    | none => rfl
    | some p =>
      rcases p with ⟨t,W⟩
      simp only [ih,exchange_eq]

def fast (A : PairMatrix F r n) : List (Selection n) × Selection n :=
  let x := firstPhase A
  let M := exchange x.chosen x.active (pack (Three.input A))
  let y := iterate (r/2+1) x.chosen x.active M
  (x.path ++ y.1,y.2)

theorem fast_eq (A : PairMatrix F r n) : fast A = Three.numerical A := by
  unfold fast
  rw [firstPhase_eq]
  simp only [iterate_eq,exchange_eq,unpack_pack,Three.numerical]

end UMP.Stored
