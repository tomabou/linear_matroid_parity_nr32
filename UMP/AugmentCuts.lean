import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Signed refinement of a nonsingular exchange

For the bipartite alternating chart, the Pfaffian is (up to a fixed sign) an
ordinary determinant. Thus it suffices to group the *signed* summands of the
determinant. Each matching remembers every cut respected both by its edges
and by the mate edges. Among the nonzero groups take one with the most cuts.
A determinant that masks off all crossing entries then equals that group's
sum, even if the characteristic is two.
-/

namespace UMP.Augment

open Equiv Finset

noncomputable section
open scoped Classical

/-- A finite version of the maximal noncancelling refinement argument. -/
theorem maximal_refinement {ι β R : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] [AddCommMonoid R] (c : ι → Finset β) (w : ι → R)
    (hw : ∑ x, w x ≠ 0) :
    ∃ x, (∑ y with c x ⊆ c y, w y) ≠ 0 := by
  classical
  let v (s : Finset β) := ∑ y with c y = s, w y
  have hv : ∑ s, v s ≠ 0 := by
    unfold v
    rwa [Finset.sum_fiberwise]
  let A := univ.filter fun s => v s ≠ 0
  have ha : A.Nonempty := by
    obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero hv
    exact ⟨s, mem_filter.mpr ⟨hs, h⟩⟩
  obtain ⟨s, hs, hmax⟩ := A.exists_max_image Finset.card ha
  have hs0 := (mem_filter.mp hs).2
  obtain ⟨x, hx, _⟩ := exists_ne_zero_of_sum_ne_zero hs0
  refine ⟨x, ?_⟩
  rw [(mem_filter.mp hx).2]
  let T := univ.filter fun t : Finset β => s ⊆ t
  have hvT : ∑ t ∈ T, v t = v s := by
    refine sum_eq_single_of_mem s (mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩) ?_
    intro t ht hts
    by_contra h
    exact hts (eq_of_subset_of_card_le (mem_filter.mp ht).2
      (hmax t (mem_filter.mpr ⟨mem_univ _, h⟩))).symm
  have hne : ∑ t ∈ T, v t ≠ 0 := hvT ▸ hs0
  unfold v at hne
  rw [sum_fiberwise_eq_sum_filter] at hne
  simpa only [T, mem_filter, mem_univ, true_and] using hne

variable {α F : Type*} [Fintype α] [DecidableEq α] [Field F]

/-- A mate-closed set. Fixed points of the mate permutation are singletons. -/
def Closed (a : Perm α) (s : Finset α) : Prop := ∀ i, a i ∈ s ↔ i ∈ s

/-- The profile of a permutation includes all unions of connected components. -/
def cuts (a b σ : Perm α) : Finset (Finset α × Finset α) :=
  univ.filter fun U => Closed a U.1 ∧ Closed b U.2 ∧ ∀ j, σ j ∈ U.1 ↔ j ∈ U.2

theorem mem_cuts {a b σ : Perm α} {s t : Finset α} :
    (s,t) ∈ cuts a b σ ↔ Closed a s ∧ Closed b t ∧ ∀ j, σ j ∈ s ↔ j ∈ t := by
  simp only [cuts, mem_filter, mem_univ, true_and]

def Aligned (a b σ : Perm α) (i j : α) : Prop :=
  ∀ U ∈ cuts a b σ, i ∈ U.1 ↔ j ∈ U.2

theorem align_iff_subset (a b σ τ : Perm α) :
    (∀ j, Aligned a b σ (τ j) j) ↔ cuts a b σ ⊆ cuts a b τ := by
  constructor
  · intro h U hU
    rcases U with ⟨s,t⟩
    obtain ⟨hs,ht,_⟩ := mem_cuts.mp hU
    exact mem_cuts.mpr ⟨hs,ht,fun j => h j _ hU⟩
  · intro h j U hU
    rcases U with ⟨s,t⟩
    exact (mem_cuts.mp (h hU)).2.2 j

def masked (a b σ : Perm α) (M : Matrix α α F) : Matrix α α F :=
  Matrix.of fun i j => if Aligned a b σ i j then M i j else 0

theorem det_masked (a b σ : Perm α) (M : Matrix α α F) :
    (masked a b σ M).det =
      ∑ τ : Perm α with cuts a b σ ⊆ cuts a b τ, Perm.sign τ • ∏ j, M (τ j) j := by
  classical
  rw [Matrix.det_apply, Finset.sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  by_cases h : cuts a b σ ⊆ cuts a b τ
  · rw [ite_eq_left h]
    apply congrArg (fun z : F => Perm.sign τ • z)
    refine prod_congr rfl fun j _ => ?_
    exact ite_eq_left ((align_iff_subset _ _ _ _).mpr h j)
  · rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt (align_iff_subset _ _ _ _).mp h)
    rw [prod_eq_zero (f := fun z => masked a b σ M (τ z) z) (mem_univ j) (show masked a b σ M (τ j) j = 0 from ite_eq_right hj),
      smul_zero]

theorem exists_masked (a b : Perm α) (M : Matrix α α F) (h : M.det ≠ 0) :
    ∃ σ, (masked a b σ M).det ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ,hσ⟩ := maximal_refinement (cuts a b)
    (fun τ => Perm.sign τ • ∏ j, M (τ j) j) h
  refine ⟨σ, ?_⟩
  rwa [det_masked]

/-- Split a triangular matrix along any subset, without choosing numeric indices. -/
theorem det_split (M : Matrix α α F) (s : Finset α)
    (h : ∀ i, i ∈ s → ∀ j, j ∉ s → M i j = 0) :
    M.det = (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det *
      (M.submatrix (fun i : {x // x ∉ s} => i.val)
        (fun i : {x // x ∉ s} => i.val)).det := by
  let e := Equiv.sumCompl (fun i => i ∈ s)
  let u := fun i : ↥s => i.val
  let v := fun i : {x // x ∉ s} => i.val
  have he : M.submatrix e e = Matrix.fromBlocks (M.submatrix u u) 0
      (M.submatrix v u) (M.submatrix v v) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact h _ i.property _ j.property
    | inr i => cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e M, he, Matrix.det_fromBlocks_zero₁₂]

end

end UMP.Augment
