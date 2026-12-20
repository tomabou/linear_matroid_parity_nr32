import UMP.UnitCellPhase

/-! # Preserving both order and the first early exit under a local cost bound -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

def Cheaper (cap : ℕ) (p q : X × ℕ) :=
  q.2 ≤ cap → p.1 = q.1 ∧ p.2 ≤ q.2

theorem iterate_le {cap : ℕ} {p q : ℕ → X → X × ℕ}
    (le : ∀ i x, Cheaper cap (p i x) (q i x)) (li : List ℕ) (x : X) :
    Cheaper cap (iterate p li x) (iterate q li x) := by
  induction li generalizing x with
  | nil => exact fun _ => ⟨rfl,le_rfl⟩
  | cons i l ih =>
    intro h
    simp only [iterate] at h ⊢
    obtain ⟨out,cost⟩ := le i x (by omega)
    rw [out]
    obtain ⟨res,w⟩ := ih (q i x).1 (by omega)
    exact ⟨res,Nat.add_le_add (Nat.add_le_add_right cost 2) w⟩

theorem stopping_le {cap : ℕ} {p q : ℕ → X → (X × Bool) × ℕ}
    (le : ∀ i x, Cheaper cap (p i x) (q i x)) (li : List ℕ) (x : X) :
    Cheaper cap (stopping p li x) (stopping q li x) := by
  induction li generalizing x with
  | nil => exact fun _ => ⟨rfl,le_rfl⟩
  | cons i l ih =>
    intro h
    simp only [stopping] at h ⊢
    obtain ⟨out,cost⟩ := le i x (by split at h <;> dsimp only at h <;> omega)
    rw [out]
    cases flag : (q i x).1.2 with
    | true => exact ⟨rfl,Nat.add_le_add_right cost 2⟩
    | false =>
      simp only [flag,Bool.false_eq_true,ite_false] at h ⊢
      obtain ⟨res,w⟩ := ih (q i x).1.1 (by omega)
      exact ⟨res,Nat.add_le_add (Nat.add_le_add_right cost 3) w⟩

end UMP.UnitCost.ProbeCell
