import UMP.FrozenDet
import UMP.ShellDeterminant

/-! # Signed expansion at a cut in the original indexing

Each contributing permutation leaves the cut by one admissible row,
with every other edge on just one side. Keep all signs in the scalar
field, with no hypothesis on characteristic or invertibility.
-/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def Through (R C X : Finset I) (σ : Equiv.Perm I) (j : I) : Prop :=
  σ j ∈ X ∧ σ j ∈ R ∧ j ∉ C ∧ ∀ k, k ≠ j → (σ k ∈ R ↔ k ∈ C)

def Exits (M : Matrix I I F) (R C X : Finset I) : Prop :=
  ∀ σ : Equiv.Perm I, (∀ j, M (σ j) j ≠ 0) → ∃ j, Through R C X σ j

def slice (M : Matrix I I F) (R C : Finset I) (x : I) : Matrix I I F :=
  Matrix.of fun i j =>
    if i ∈ R then
      if j ∈ C ∨ i = x then M i j else 0
    else if j ∈ C then 0 else M i j

omit [Fintype I] in
theorem Through.active {j : I} (h : Through R C X σ j) (M : Matrix I I F) :
    ∀ k, slice M R C (σ j) (σ k) k = M (σ k) k := by
  intro k
  by_cases e : k = j
  · subst k
    simp [slice,h.2.1]
  · by_cases m : k ∈ C <;> simp [slice,h.2.2.2 k e,m]

theorem Exits.partition (h : Exits M R C X) :
    M.det = ∑ x ∈ X, (slice M R C x).det := by
  simp only [Matrix.det_apply']
  rw [sum_comm (s := X)]
  refine sum_congr rfl fun σ _ => ?_
  by_cases nz : ∀ j, M (σ j) j ≠ 0
  · obtain ⟨j,hj⟩ := h σ nz
    rw [sum_eq_single_of_mem _ hj.1]
    · simp_rw [hj.active M]
    · intro x _ ne
      have z : slice M R C x (σ j) j = 0 := by
        simp [slice,hj.2.1,hj.2.2.1,Ne.symm ne]
      rw [prod_eq_zero (f := fun i => slice M R C x (σ i) i) (mem_univ j) z,mul_zero]
  · push Not at nz
    obtain ⟨j,hj⟩ := nz
    rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj,mul_zero]
    symm
    refine sum_eq_zero fun x _ => ?_
    have z : slice M R C x (σ j) j = 0 := by simp [slice,hj]
    rw [prod_eq_zero (f := fun i => slice M R C x (σ i) i) (mem_univ j) z,mul_zero]

end UMP.Shell.Contact
