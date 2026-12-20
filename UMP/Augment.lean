import UMP.AugmentOrbit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The bipartite subdivision theorem

For any square minor with paired columns and paired rows except for the
singletons, decompose all the singletons in pairs into disjoint legal gains
using nonsingular subminors in the original chart. All signs are retained by
the determinant calculation; no random specialisation is used.
-/

namespace UMP.Augment
open Equiv Finset

noncomputable section
open scoped Classical

variable {α F : Type*} [Fintype α] [DecidableEq α] [Field F]

omit [Fintype α] [DecidableEq α] in
theorem app_inv (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

omit [Fintype α] [DecidableEq α] in
theorem inv_app (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

/-- Carry a column mate to the row side of a matching. -/
def carry (σ b : Perm α) : Perm α := σ * b * σ⁻¹

omit [Fintype α] [DecidableEq α] in
theorem carry_inv {b : Perm α} (σ : Perm α) (hb : Function.Involutive b) :
    Function.Involutive (carry σ b) := by
  intro x
  simp only [carry, Perm.mul_apply, inv_app, hb _, app_inv]

omit [Fintype α] [DecidableEq α] in
theorem carry_free {b : Perm α} (σ : Perm α) (hb : ∀ i, b i ≠ i) :
    ∀ j, carry σ b j ≠ j := by
  intro j h
  apply hb (σ⁻¹ j)
  simpa only [carry, Perm.mul_apply, inv_app] using congrArg (σ⁻¹ : Perm α) h

omit [Fintype α] [DecidableEq α] in
theorem closed_pow {g : Perm α} {s : Finset α} (h : Closed g s) (x : α) (n : ℕ) :
    (g ^ n) x ∈ s ↔ x ∈ s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply g _, h, ih]

theorem closed_carry {a b σ : Perm α} {s t : Finset α}
    (h : (s,t) ∈ cuts a b σ) : Closed (carry σ b * a) s := by
  obtain ⟨ha,hb,he⟩ := mem_cuts.mp h
  intro i
  change σ (b (σ⁻¹ (a i))) ∈ s ↔ i ∈ s
  rw [he, hb, ← he, app_inv, ha]

theorem aligned_inside {a b σ : Perm α} {x i j : α}
    (hi : i ∈ orbit (carry σ b * a) x) (hj : j ∈ orbit (carry σ b * a) x) :
    Aligned a b σ i (σ⁻¹ j) := by
  rintro ⟨s,t⟩ h
  obtain ⟨n,hn⟩ := (mem_orbit.mp hi).exists_nat_pow_eq
  obtain ⟨m,hm⟩ := (mem_orbit.mp hj).exists_nat_pow_eq
  change i ∈ s ↔ σ⁻¹ j ∈ t
  rw [← (mem_cuts.mp h).2.2, app_inv, ← hn, ← hm,
    closed_pow (closed_carry h), closed_pow (closed_carry h)]

theorem not_aligned_outside {a b σ : Perm α} {s : Finset α} {i j : α}
    (ha : Closed a s) (hc : Closed (carry σ b) s) (hi : i ∈ s) (hj : j ∉ s) :
    ¬Aligned a b σ i (σ⁻¹ j) := by
  let t := univ.filter fun z => σ z ∈ s
  have ht : ∀ z, σ z ∈ s ↔ z ∈ t := by simp [t]
  have hb : Closed b t := by
    intro z
    rw [← ht, ← ht]
    simpa only [carry, Perm.mul_apply, inv_app] using hc (σ z)
  intro h
  apply hj
  have hu := (ht _).mpr ((h (s,t) (mem_cuts.mpr ⟨ha,hb,ht⟩)).mp hi)
  rwa [app_inv] at hu

/-- A single admissible subexchange in the old chart. Each column j of the
new minor has original index σ⁻¹ j. Its length in original pairs is |s| - 1. -/
def Piece (a b : Perm α) (M : Matrix α α F) (σ : Perm α) (s : Finset α) : Prop :=
  Closed a s ∧ Closed (carry σ b) s ∧
  (s.filter (fun i => a i = i)).card = 2 ∧
  (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => σ⁻¹ i.val)).det ≠ 0

theorem piece_of_mask {a b σ : Perm α} {M : Matrix α α F}
    (ha : Function.Involutive a) (hb : Function.Involutive b) (hb' : ∀ z, b z ≠ z)
    (h : (masked a b σ M).det ≠ 0) {x : α} (hx : a x = x) :
    Piece a b M σ (orbit (carry σ b * a) x) := by
  let s := orbit (carry σ b * a) x
  have hc := carry_inv σ hb
  have h₁ := closed_orbit_left ha hc hx
  have h₂ := closed_orbit_right ha hc hx
  refine ⟨h₁,h₂,two_ends ha hc (carry_free σ hb') hx,?_⟩
  let N := (masked a b σ M).submatrix id (σ⁻¹ : Perm α)
  have hN : N.det ≠ 0 := by
    intro hzero
    have he : (N.submatrix id σ) = masked a b σ M := by
      ext i j
      simp only [N, Matrix.submatrix_apply, id_eq, inv_app]
    apply h
    rw [← he, Matrix.det_permute', hzero, mul_zero]
  have hzero : ∀ i, i ∈ s → ∀ j, j ∉ s → N i j = 0 := by
    intro i hi j hj
    exact ite_eq_right (not_aligned_outside h₁ h₂ hi hj)
  have hin : N.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val) =
      M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => σ⁻¹ i.val) := by
    ext i j
    exact ite_eq_left (aligned_inside i.property j.property)
  rw [det_split N s hzero, hin] at hN
  exact left_ne_zero_of_mul hN

def singles (a : Perm α) := univ.filter fun i => a i = i

/-- Subdivision in characteristic two or any other characteristic. The single
matching σ is only a reindexing: nonsingularity is proved for every full
subdeterminant, *not* inferred from one permutation term. -/
theorem subdivision {a b : Perm α} {M : Matrix α α F}
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hb' : ∀ z, b z ≠ z) (hM : M.det ≠ 0) :
    ∃ (σ : Perm α) (P : Finset (Finset α)),
      (∀ s ∈ P, Piece a b M σ s) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧
      ((P.biUnion id).filter fun i => a i = i) = singles a ∧
      2 * P.card = (singles a).card ∧
      ∑ s ∈ P, s.card ≤ Fintype.card α := by
  obtain ⟨σ,hσ⟩ := exists_masked a b M hM
  let g := carry σ b * a
  let P := (singles a).image (orbit g)
  have hp : ∀ s ∈ P, Piece a b M σ s := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact piece_of_mask ha hb hb' hσ (mem_filter.mp hx).2
  have hd : (P : Set (Finset α)).PairwiseDisjoint id := by
    intro s hs t ht hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    exact orbit_disjoint hne
  have hS : ((P.biUnion id).filter fun i => a i = i) = singles a := by
    ext i
    simp only [mem_filter, singles, mem_univ, true_and]
    refine ⟨fun h => h.2, fun hi => ⟨?_,hi⟩⟩
    exact mem_biUnion.mpr ⟨orbit g i,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi⟩), mem_own_orbit _ _⟩
  refine ⟨σ,P,hp,hd,hS,?_,?_⟩
  · have hd' : (P : Set (Finset α)).PairwiseDisjoint
        (fun s => (id s).filter (fun i => a i = i)) :=
      fun _ hs _ ht hne => (hd hs ht hne).mono (filter_subset _ _) (filter_subset _ _)
    rw [← hS, filter_biUnion, card_biUnion hd']
    simp only [id_eq]
    rw [sum_const_nat (m := 2) (fun s hs => (hp s hs).2.2.1), Nat.mul_comm]
  · simpa only [id_eq, card_biUnion hd] using
      (card_le_univ (P.biUnion id))

/-- The cost of a block of q gains is at least q times the shortest cost.
Here |α| is the number of replaced rows, including the 2q singletons. -/
theorem block_bound {a b : Perm α} {M : Matrix α α F} {q d : ℕ}
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hb' : ∀ z, b z ≠ z) (hM : M.det ≠ 0) (hs : (singles a).card = 2*q)
    (hshort : ∀ σ s, Piece a b M σ s → d + 1 ≤ s.card) :
    q * (d + 1) ≤ Fintype.card α := by
  obtain ⟨σ,P,hp,_,_,hc,ht⟩ := subdivision ha hb hb' hM
  rw [hs] at hc
  have hq : q = P.card := by omega
  rw [hq]
  exact le_trans (by simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := P) (f := fun _ => d+1) (g := Finset.card)
      (fun s h => hshort σ s (hp _ h)))) ht

end
end UMP.Augment
