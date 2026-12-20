import UMP.HIShellLinkSplit

/-! # Factor a crossing slice through one common interface

The matching aligns all internal columns with their rows except for
the portal. Original row and column indexing is retained by padding
with unit vectors. Thus the two signed determinants multiply exactly.
-/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def inside (M : Matrix I I F) (R : Finset I) (σ : Equiv.Perm I) : Matrix I I F :=
  Matrix.of fun i k =>
    if k ∈ R then (if i ∈ R then M i (σ.symm k) else 0) else (if i = k then 1 else 0)

def outside (M : Matrix I I F) (R C : Finset I) (σ : Equiv.Perm I) : Matrix I I F :=
  Matrix.of fun k j =>
    if j ∈ C then (if k = σ j then 1 else 0) else (if k ∈ R then 0 else M k j)

def entry (M : Matrix I I F) (C : Finset I) (x : I) : I → F :=
  fun j => if j ∈ C then 0 else M x j

theorem factor {q x : I} (h : Through R C X σ q) (hx : x ∈ R) (M : Matrix I I F) :
    slice M R C x =
      ((inside M R σ).updateCol (σ q) (Pi.single x 1)) *
      ((outside M R C σ).updateRow (σ q) (entry M C x)) := by
  have hp := h.2.1
  ext i j
  rw [Matrix.mul_apply]
  by_cases c : j ∈ C
  · have ne : j ≠ q := fun e => h.2.2.1 (e ▸ c)
    have r := (h.2.2.2 j ne).mpr c
    have a : σ j ≠ σ q := σ.injective.ne ne
    rw [sum_eq_single_of_mem (σ j) (mem_univ _)]
    · simp [a,slice,inside,outside,c,r]
    · intro k _ nk
      by_cases eq : k = σ q
      · subst k
        simp [entry,c]
      · simp [eq,outside,c,nk]
  by_cases m : i ∈ R
  · rw [sum_eq_single_of_mem (σ q) (mem_univ _)]
    · by_cases e : i = x <;> simp [slice,entry,c,m,e]
    · intro k _ ne
      by_cases r : k ∈ R
      · simp [outside,ne,c,r]
      · have z : i ≠ k := fun e => r (e ▸ m)
        simp [inside,ne,r,z]
  · have ne : i ≠ σ q := fun e => m (e.symm ▸ hp)
    have a : i ≠ x := fun e => m (e.symm ▸ hx)
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [ne,slice,inside,outside,m,c]
    · intro k _ nk
      by_cases e : k = σ q
      · subst k
        simp [a]
      · simp [e,inside,m,Ne.symm nk]

end UMP.Shell.Contact
