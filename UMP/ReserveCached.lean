import UMP.ReserveTests

/-!
# Keep one packed table until an accepted change

The remaining labels and the table are arguments of the loop. A
rejection keeps both the chosen set and the same packed array.
-/

namespace UMP.Reserve
open Dictionary Cover Candidates
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def prepare (A : PairMatrix F r n) (s : Selection n) :=
  Guarded.packAt A s (Blocks.active A s)

def packedScan (A : PairMatrix F r n) (a : ℕ) :
    List (Fin n) → (s : Selection n) → Stored.Packed F s (Blocks.active A s) → Round n
  | [],s,_ => ⟨([],s),0⟩
  | j :: js,s,T =>
    let v := probe A (onTable T js.toFinset j a)
    match v.1 with
    | none =>
      let rest := packedScan A a js s T
      ⟨rest.answer,v.2 + rest.calls⟩
    | some t =>
      let rest := packedScan A a js t (prepare A t)
      ⟨(t :: rest.answer.1,rest.answer.2),v.2 + rest.calls⟩

def cached (A : PairMatrix F r n) (a : ℕ) (xs : List (Fin n)) (s : Selection n) :=
  packedScan A a xs s (prepare A s)

theorem cached_eq (A : PairMatrix F r n) (a : ℕ) (xs : List (Fin n)) (s : Selection n) :
    cached A a xs s = scan A a xs s := by
  unfold cached
  induction xs generalizing s with
  | nil => rfl
  | cons j js ih =>
    rw [packedScan,scan]
    simp only [ih]
    rfl

end UMP.Reserve
