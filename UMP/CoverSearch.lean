import UMP.CoverClauses
import UMP.TwoSatParallel

/-!
# Exact search for the coordinate guard certificate

The two constant orientations are checked first. If both fail, the
binary clause solver returns a valid orientation or a proof that this
class of certificates is exhausted. Absence of this certificate makes
no assertion about the attainable cardinality.
-/

namespace UMP.Cover.Binary
open Augment Dictionary TwoSat Finset

variable {F : Type} [Field F] [DecidableEq F] {r n q : ℕ} {s : Selection n}
  {Z : Finset (Fin r)} {A : PairMatrix F r n}

def zeros (n : ℕ) : Fin n → Bool := fun _ => false
def ones (n : ℕ) : Fin n → Bool := fun _ => true

def search (e : F ≃ Fin q) (M : Data F s Z) : Option (Fin n → Bool) :=
  if check M (zeros n) then some (zeros n)
  else if check M (ones n) then some (ones n)
  else (TwoSat.Parallel.solve (clauses e M)).map chosen

def Certifies (A : PairMatrix F r n) (s : Selection n) (side : Fin n → Bool) :=
  ∀ j, Hits A (guard A s side) j

theorem search_spec (e : F ≃ Fin q) (h : Completed A s Z) :
    match search e (fundamental h) with
    | some side => Certifies A s side ∧ Optimal A s
    | none => ∀ side, ¬ Certifies A s side := by
  have conclude (x : Fin n → Bool) (hx : Certifies A s x) :
      Certifies A s x ∧ Optimal A s :=
    ⟨hx, guard_optimal h.independent _ (fun j _ => hx j)⟩
  unfold search
  by_cases hz : check (fundamental h) (zeros n) = true
  · rw [ite_eq_left hz]
    exact conclude _ ((check_iff h _).mp hz)
  rw [ite_eq_right hz]
  by_cases ho : check (fundamental h) (ones n) = true
  · rw [ite_eq_left ho]
    exact conclude _ ((check_iff h _).mp ho)
  rw [ite_eq_right ho]
  have hs := TwoSat.Parallel.solve_spec (clauses e (fundamental h))
  cases he : TwoSat.Parallel.solve (clauses e (fundamental h)) with
  | none =>
    rw [he] at hs
    exact fun _ hx => hs _ (complete e h hx)
  | some f =>
    rw [he] at hs
    exact conclude _ (sound e h hs)

theorem found_iff (e : F ≃ Fin q) (h : Completed A s Z) :
    (search e (fundamental h)).isSome = true ↔ ∃ side, Certifies A s side := by
  have hv := search_spec e h
  cases he : search e (fundamental h) with
  | none =>
    rw [he] at hv
    exact ⟨fun h => by contradiction, fun ⟨u,hu⟩ => (hv u hu).elim⟩
  | some u =>
    rw [he] at hv
    exact ⟨fun _ => ⟨u,hv.1⟩,fun _ => rfl⟩

theorem zero_found (e : F ≃ Fin q) (h : Completed A s Z) (hz : Certifies A s (zeros n)) :
    search e (fundamental h) = some (zeros n) := by
  rw [search,ite_eq_left ((check_iff h _).mpr hz)]

end UMP.Cover.Binary
