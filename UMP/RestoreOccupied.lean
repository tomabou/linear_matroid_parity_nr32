import UMP.RestoreSelect
import UMP.RestoreBridge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signed terminal directions and two-sided substitution

The first two identities are the occupied formulas of §7.2 in terms of
ordinary signed cofactors. The last theorem also covers complementary
determinants in which *both* rows and columns use genuine child directions.
-/

namespace UMP.Restore

open Matrix

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] [Fintype I]

/-- The signed null direction for appending a target column. -/
def endCofactor (B : Matrix I I K) (v : I → K) : K × (I → K) :=
  (B.det, fun i => -(B.updateCol i v).det)

theorem endCofactor_eq (B : Matrix I I K) (v : I → K) (hb : B.det ≠ 0) :
    endCofactor B v = B.det • ((1 : K), -(B⁻¹ *ᵥ v)) := by
  have h : B.det • (B⁻¹ *ᵥ v) = B.cramer v :=
    B.det_smul_inv_mulVec_eq_cramer v (isUnit_iff_ne_zero.mpr hb)
  apply Prod.ext
  · simp [endCofactor]
  · change -(B.cramer v) = B.det • (-(B⁻¹ *ᵥ v))
    rw [smul_neg, h]

theorem endCofactor_null (B : Matrix I I K) (v : I → K) :
    (endCofactor B v).1 • v + B *ᵥ (endCofactor B v).2 = 0 := by
  change B.det • v + B *ᵥ (-(B.cramer v)) = 0
  rw [mulVec_neg, mulVec_cramer, add_neg_cancel]

/-- Delete one row. Expansion along its unit replacement fixes the signs. -/
def slotCofactor (B : Matrix I I K) (r : I) : I → K :=
  fun i => (B.updateRow r (Pi.single i 1)).det

theorem slotCofactor_eq (B : Matrix I I K) (r : I) (hb : B.det ≠ 0) :
    slotCofactor B r = B.det • (B⁻¹ *ᵥ Pi.single r 1) := by
  have h : B.det • (B⁻¹ *ᵥ Pi.single r 1) = B.cramer (Pi.single r 1) :=
    B.det_smul_inv_mulVec_eq_cramer _ (isUnit_iff_ne_zero.mpr hb)
  rw [h, cramer_eq_adjugate_mulVec, mulVec_single_one]
  funext i
  exact (adjugate_apply B i r).symm

section Witness

variable {V W T U : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Realize the sparse contact without using a span vector as a true output. -/
theorem occupied_child {L : Set T} {R : Set U} {left : T → V} {right : U → W}
    (contact : V →ₗ[K] W →ₗ[K] K) (z : (I → K) →ₗ[K] K)
    (B : Matrix I I K) (r : I) (hb : B.det ≠ 0)
    (hz : z (B⁻¹ *ᵥ Pi.single r 1) ≠ 0)
    {u : V} {v : W} (hu : u ∈ Submodule.span K (left '' L))
    (hv : v ∈ Submodule.span K (right '' R)) (h : contact u v ≠ 0) :
    ∃ a ∈ L, ∃ b ∈ R, z (contact (left a) (right b) • slotCofactor B r) ≠ 0 := by
  obtain ⟨a, ha, b, hb', hc⟩ := genuine_contact contact hu hv h
  refine ⟨a, ha, b, hb', ?_⟩
  rw [slotCofactor_eq B r hb, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero hc (mul_ne_zero hb hz)

theorem occupied_real {L : Set T} {left : T → V} (contact : V →ₗ[K] K)
    (z : (K × (I → K)) →ₗ[K] K) (B : Matrix I I K) (v : I → K)
    (hb : B.det ≠ 0) (hz : z (1, -(B⁻¹ *ᵥ v)) ≠ 0) {u : V}
    (hu : u ∈ Submodule.span K (left '' L)) (h : contact u ≠ 0) :
    ∃ a ∈ L, z (contact (left a) • endCofactor B v) ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := genuine contact hu h
  refine ⟨a, ha, ?_⟩
  rw [endCofactor_eq B v hb, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero hc (mul_ne_zero hb hz)

omit [Fintype I] [DecidableEq I] in
/-- An unequal ratio on the returned edge recovers a true prefix for the
signed combination, rather than a prefix for each endpoint separately. -/
theorem ratio_prefix {L : Set T} {left : T → V} {u : V}
    (hu : u ∈ Submodule.span K (left '' L)) (a : I → V →ₗ[K] K) (β : I → K)
    (i j : I) (hi : β i ≠ 0) (hj : β j ≠ 0) (hd : a i u / β i ≠ a j u / β j) :
    ∃ q ∈ L, β j * a i (left q) - β i * a j (left q) ≠ 0 := by
  have h : minor (fun k => a k u) β i j ≠ 0 :=
    (ratios_differ hi hj).mp hd
  have h' : (β j • a i - β i • a j) u ≠ 0 := by
    simpa only [minor, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_comm] using h
  obtain ⟨q, hq, hn⟩ := genuine _ hu h'
  exact ⟨q, hq, hn⟩

end Witness

/-- Replace the old interior in a prefix. No new label in the child was
already used, and the combined size counts just the change of that child. -/
theorem merge_child {E : Type*} [DecidableEq E]
    {inside old pref next : Finset E} (hold : pref ∩ inside = old)
    (hnew : old ⊆ next) (hin : next ⊆ inside) :
    (pref ∪ next) ∩ inside = next ∧ Disjoint pref (next \ old) ∧
    (pref ∪ next).card + old.card = pref.card + next.card := by
  have hi : pref ∩ next = old := by
    rw [← hold] at hnew ⊢
    exact Finset.Subset.antisymm
      (Finset.inter_subset_inter (fun _ hx => hx) hin)
      (Finset.subset_inter Finset.inter_subset_left hnew)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hp⟩
      · exact hnew (hold ▸ Finset.mem_inter.mpr ⟨hx, hp⟩)
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hin hx⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hy
    exact ho (hi ▸ Finset.mem_inter.mpr ⟨hx, hn⟩)
  · rw [← hi, Finset.card_union_add_card_inter]

theorem occupied_length {D t m f g l : ℕ} (ht : t < l) (hm : m ≤ g)
    (hf : t + f = D) (hg : l + g = D) : (g - m) + (l - t) = f - m := by
  omega

section Both

variable {V W T U : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Mixed low / high determinant. A fixed slot is a singleton menu. -/
def link (A : ∀ i j, V i →ₗ[K] W j →ₗ[K] K) (x : ∀ i, V i) (y : ∀ j, W j) :
    Matrix I I K := Matrix.of fun i j => A i j (x i) (y j)

private theorem rows_exist (proj : ∀ i, V i →ₗ[K] (I → K))
    {eligible : ∀ i, Set (T i)} {dir : ∀ i, T i → V i}
    {ask : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ} {budget : I → ℕ}
    (hask : Responds eligible dir ask budget) (x : ∀ i, V i)
    (hx : ∀ i, x i ∈ Submodule.span K (dir i '' eligible i))
    (hne : (Matrix.of fun i => proj i (x i)).det ≠ 0) :
    ∃ a : ∀ i, T i, (∀ i, a i ∈ eligible i) ∧
      (Matrix.of fun i => proj i (dir i (a i))).det ≠ 0 := by
  let ids := (Finset.univ : Finset I).toList
  have cover : ∀ i, i ∈ ids := by simp [ids]
  let f : MultilinearMap K V K :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap proj
  let r := replace f dir ask ids (fun i => .inl (x i))
  obtain ⟨hr, _, ht⟩ := replace_det proj hask ids cover x hx hne
  choose a ha htag using ht
  have he : (fun i => dir i (a i)) = values dir r.1 := by
    funext i
    have hi : r.1 i = .inr (a i) := htag i
    simp [values, hi]
  refine ⟨a, ha, ?_⟩
  have he' : (Matrix.of fun i => proj i (dir i (a i))) =
      (Matrix.of fun i => proj i (values dir r.1 i)) :=
    congrArg (fun z : ∀ i, V i => Matrix.of fun i => proj i (z i)) he
  rw [he']
  exact hr

/-- Realize the rows first and use the transpose of the updated matrix for
the columns. Both sets of tags coexist in the same nonzero determinant. -/
theorem two_sided_det (A : ∀ i j, V i →ₗ[K] W j →ₗ[K] K)
    {L : ∀ i, Set (T i)} {R : ∀ i, Set (U i)}
    {left : ∀ i, T i → V i} {right : ∀ i, U i → W i}
    {askL : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ}
    {askR : ∀ i, (W i →ₗ[K] K) → Option (U i) × ℕ}
    {budgetL budgetR : I → ℕ} (hl : Responds L left askL budgetL)
    (hr : Responds R right askR budgetR) (x : ∀ i, V i) (y : ∀ i, W i)
    (hx : ∀ i, x i ∈ Submodule.span K (left i '' L i))
    (hy : ∀ i, y i ∈ Submodule.span K (right i '' R i))
    (hn : (link A x y).det ≠ 0) :
    ∃ (a : ∀ i, T i) (b : ∀ i, U i), (∀ i, a i ∈ L i) ∧ (∀ i, b i ∈ R i) ∧
      (link A (fun i => left i (a i)) (fun j => right j (b j))).det ≠ 0 := by
  let p : ∀ i, V i →ₗ[K] (I → K) := fun i =>
    LinearMap.pi fun j => (A i j).flip (y j)
  obtain ⟨a, ha, ha'⟩ := rows_exist p hl x hx hn
  let q : ∀ j, W j →ₗ[K] (I → K) := fun j =>
    LinearMap.pi fun i => A i j (left i (a i))
  have hq : (Matrix.of fun j => q j (y j)).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact ha'
  obtain ⟨b, hb, hb'⟩ := rows_exist q hr y hy hq
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← Matrix.det_transpose]
  exact hb'

end Both

end UMP.Restore
