import UMP.Sweep

/-! # Concrete vector state for the numerical singleton sweep -/

namespace UMP.Stored
open Finset UnitPhase
variable {r n : ℕ} {F : Type}

abbrev Buffer (F : Type) (r n : ℕ) := Vector (Vector (F × F) n) r

def build (M : PairMatrix F r n) : Buffer F r n :=
  Vector.ofFn fun x => Vector.ofFn fun j => (M x (j,false), M x (j,true))

def read (T : Buffer F r n) : PairMatrix F r n :=
  Matrix.of fun x j => if j.2 then T[x.val][j.1.val].2 else T[x.val][j.1.val].1

@[simp] theorem read_build (M : PairMatrix F r n) : read (build M) = M := by
  ext x j
  rcases j with ⟨j,b⟩
  cases b <;> simp [build,read]

variable [Field F] [DecidableEq F]

def sweep : List (Fin n) → Selection n → Finset (Fin r) → Buffer F r n → Result F r n
  | [],s,Z,T => ⟨[],s,Z,read T⟩
  | i :: xs,s,Z,T =>
    if i ∈ s then sweep xs s Z T
    else
      match findPivot (read T) Z i with
      | none => sweep xs s Z T
      | some (x,y) =>
        let t := insert i s
        let U := build (update (read T) i x.val y.val)
        let rest := sweep xs t (drop Z x y) U
        {rest with path := t :: rest.path}

theorem sweep_eq (xs : List (Fin n)) (s : Selection n) (Z : Finset (Fin r))
    (T : Buffer F r n) : sweep xs s Z T = pivots xs s Z (read T) := by
  induction xs generalizing s Z T with
  | nil => rfl
  | cons i xs ih =>
    rw [sweep,pivots]
    by_cases hi : i ∈ s
    · simp only [hi,ite_true,ih]
    · simp only [hi,ite_false]
      cases findPivot (read T) Z i with
      | none => exact ih _ _ _
      | some p =>
        rcases p with ⟨x,y⟩
        simp only [ih,read_build,store_eq]

def firstPhase (A : PairMatrix F r n) := sweep (List.finRange n) ∅ univ (build A)

theorem firstPhase_eq (A : PairMatrix F r n) : firstPhase A = UnitPhase.numerical A := by
  simp only [firstPhase,sweep_eq,read_build,UnitPhase.numerical]

end UMP.Stored
