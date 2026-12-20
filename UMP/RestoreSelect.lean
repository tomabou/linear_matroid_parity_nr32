import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Replacing span witnesses by genuine directions (§§7.1–7.2)

A direction can be a linear combination of genuine supports. The code keeps the
support tag, not just the vector, when it replaces a direction. At each step the
linear functional is recomputed from the *current* tuple. The cost below counts
the work returned by the child responders, not the cost of evaluating an
arbitrary multilinear map.

The finite-list responder is an executable reference implementation. In the
fast version the response to the same linear query is computed recursively.
-/

namespace UMP.Restore

variable {K : Type*} [Field K]

section Single

variable {V W Tag : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A nonzero evaluation on a span has a genuine witness, with its tag. -/
theorem genuine {eligible : Set Tag} {dir : Tag → V}
    (z : V →ₗ[K] K) {x : V} (hx : x ∈ Submodule.span K (dir '' eligible))
    (hne : z x ≠ 0) : ∃ q ∈ eligible, z (dir q) ≠ 0 := by
  by_contra h
  apply hne
  have hsub : Submodule.span K (dir '' eligible) ≤ LinearMap.ker z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      by_contra hq'
      exact h ⟨q, hq, hq'⟩)
  exact LinearMap.mem_ker.mp (hsub hx)

/-- The first replacement of an occupied contact uses the old right-hand
direction. The second uses the new, genuinely realized left-hand direction. -/
theorem genuine_contact {Tag' : Type*}
    {A : Set Tag} {B : Set Tag'} {u : Tag → V} {v : Tag' → W}
    (contact : V →ₗ[K] W →ₗ[K] K)
    {x : V} {y : W} (hx : x ∈ Submodule.span K (u '' A))
    (hy : y ∈ Submodule.span K (v '' B)) (hne : contact x y ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ B, contact (u a) (v b) ≠ 0 := by
  obtain ⟨a, ha, h⟩ := genuine (contact.flip y) hx hne
  exact ⟨a, ha, genuine (contact (u a)) hy h⟩

/-- Scan a concrete list until the requested evaluation is nonzero.
The second component counts the exact number of evaluations. -/
def scan [DecidableEq K] (dir : Tag → V) (z : V →ₗ[K] K) :
    List Tag → Option Tag × ℕ
  | [] => (none, 0)
  | q :: rest =>
    if z (dir q) = 0 then
      let p := scan dir z rest
      (p.1, p.2 + 1)
    else (some q, 1)

theorem scan_spec [DecidableEq K] (dir : Tag → V) (z : V →ₗ[K] K) (xs : List Tag) :
    (scan dir z xs).2 ≤ xs.length ∧
    (∀ q, (scan dir z xs).1 = some q → q ∈ xs ∧ z (dir q) ≠ 0) ∧
    ((scan dir z xs).1 = none → ∀ q ∈ xs, z (dir q) = 0) := by
  induction xs with
  | nil => simp [scan]
  | cons q xs ih =>
    obtain ⟨hlen, hsome, hnone⟩ := ih
    by_cases h : z (dir q) = 0
    · simp only [scan, ite_eq_left h, List.length_cons]
      refine ⟨Nat.succ_le_succ hlen, ?_, ?_⟩
      · intro y hy
        obtain ⟨hmem, hne⟩ := hsome y hy
        exact ⟨List.mem_cons_of_mem _ hmem, hne⟩
      · intro hn y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact h
        · exact hnone hn y hmem
    · simp only [scan, ite_eq_right h, List.length_cons]
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
      · intro y hy
        cases hy
        exact ⟨List.mem_cons_self, h⟩
      · intro hn
        cases hn

theorem scan_success [DecidableEq K] (dir : Tag → V) (z : V →ₗ[K] K)
    {xs : List Tag} {x : V} (hx : x ∈ Submodule.span K (dir '' {q | q ∈ xs}))
    (hne : z x ≠ 0) :
    ∃ q ∈ xs, (scan dir z xs).1 = some q ∧ z (dir q) ≠ 0 ∧
      (scan dir z xs).2 ≤ xs.length := by
  obtain ⟨hlen, hsome, hnone⟩ := scan_spec dir z xs
  cases he : (scan dir z xs).1 with
  | none =>
    obtain ⟨q, hq, hn⟩ := genuine z hx hne
    exact (hn (hnone he q hq)).elim
  | some q =>
    obtain ⟨hq, hn⟩ := hsome q he
    exact ⟨q, hq, rfl, hn, hlen⟩

end Single

section Multiple

variable {I : Type*} [DecidableEq I] {V T : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Left entries are tentative vectors, right entries are genuine support tags. -/
abbrev Choices (V T : I → Type*) := ∀ i, V i ⊕ T i

def values (dir : ∀ i, T i → V i) (a : Choices V T) : ∀ i, V i :=
  fun i => Sum.elim id (dir i) (a i)

/-- Local specification of a child. Only queries with a nonzero evaluation on
the designated span reach a responder. -/
def Responds (eligible : ∀ i, Set (T i)) (dir : ∀ i, T i → V i)
    (ask : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ) (budget : I → ℕ) : Prop :=
  ∀ i (z : V i →ₗ[K] K) (x : V i),
    x ∈ Submodule.span K (dir i '' eligible i) → z x ≠ 0 →
    ∃ q ∈ eligible i, (ask i z).1 = some q ∧ z (dir i q) ≠ 0 ∧ (ask i z).2 ≤ budget i

omit [DecidableEq I] in
theorem scan_responds [DecidableEq K] (dir : ∀ i, T i → V i) (xs : ∀ i, List (T i)) :
    Responds (K := K) (fun i => {q | q ∈ xs i}) dir
      (fun i z => scan (dir i) z (xs i)) (fun i => (xs i).length) :=
  fun i z _ hx hne => scan_success (dir i) z hx hne

/-- Use one child response for each index in order. The branch returning the
unchanged tuple on failure is unreachable under the hypotheses of
'replace_spec'. -/
def replace (f : MultilinearMap K V K) (dir : ∀ i, T i → V i)
    (ask : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ) :
    List I → Choices V T → Choices V T × ℕ
  | [], a => (a, 0)
  | i :: ids, a =>
    let p := ask i (f.toLinearMap (values dir a) i)
    let b := match p.1 with
      | none => a
      | some q => Function.update a i (Sum.inr q)
    let r := replace f dir ask ids b
    (r.1, p.2 + r.2)

omit [∀ i, AddCommGroup (V i)] in
theorem values_update (dir : ∀ i, T i → V i) (a : Choices V T) (i : I) (q : T i) :
    values dir (Function.update a i (.inr q)) =
    Function.update (values dir a) i (dir i q) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [values]
  · simp [values, h]

/-- The actual run stays nonzero, produces genuine tags at all processed
indices, and charges the sum of the responder costs in the chosen order. -/
theorem replace_spec (f : MultilinearMap K V K)
    {eligible : ∀ i, Set (T i)} {dir : ∀ i, T i → V i}
    {ask : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ} {budget : I → ℕ}
    (hask : Responds eligible dir ask budget) (ids : List I) (a : Choices V T)
    (hx : ∀ i, values dir a i ∈ Submodule.span K (dir i '' eligible i))
    (hne : f (values dir a) ≠ 0) :
    let r := replace f dir ask ids a
    f (values dir r.1) ≠ 0 ∧ r.2 ≤ (ids.map budget).sum ∧
    ∀ i, (i ∈ ids ∨ ∃ q ∈ eligible i, a i = .inr q) →
      ∃ q ∈ eligible i, r.1 i = .inr q := by
  induction ids generalizing a with
  | nil =>
    simp only [replace, List.map_nil, List.sum_nil, le_refl, List.not_mem_nil,
      false_or, true_and]
    exact ⟨hne, fun _ h => h⟩
  | cons i ids ih =>
    let z := f.toLinearMap (values dir a) i
    have hz : z (values dir a i) ≠ 0 := by simpa [z] using hne
    obtain ⟨q, hq, hans, hn, hcost⟩ := hask i z _ (hx i) hz
    let b := Function.update a i (Sum.inr q)
    have hb : values dir b = Function.update (values dir a) i (dir i q) :=
      values_update dir a i q
    have hxb : ∀ j, values dir b j ∈ Submodule.span K (dir j '' eligible j) := by
      intro j
      rw [hb]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact Submodule.subset_span ⟨q, hq, rfl⟩
      · rw [Function.update_of_ne hj]
        exact hx j
    have hnb : f (values dir b) ≠ 0 := by rw [hb]; exact hn
    obtain ⟨hr, hc, ht⟩ := ih b hxb hnb
    change (ask i (f.toLinearMap (values dir a) i)).1 = some q at hans
    simp only [replace, hans, List.map_cons, List.sum_cons]
    refine ⟨hr, Nat.add_le_add hcost hc, ?_⟩
    intro j hj
    apply ht
    by_cases he : j = i
    · subst j
      exact Or.inr ⟨q, hq, Function.update_self ..⟩
    · rcases hj with hm | ⟨t, hmem, htag⟩
      · exact Or.inl ((List.mem_cons.mp hm).resolve_left he)
      · exact Or.inr ⟨t, hmem, (Function.update_of_ne he _ _).trans htag⟩

/-- Determinant specialization, with a potentially different linear projection
from each child's raw coordinate space to its row of the complementary link. -/
theorem replace_det [Fintype I] (proj : ∀ i, V i →ₗ[K] (I → K))
    {eligible : ∀ i, Set (T i)} {dir : ∀ i, T i → V i}
    {ask : ∀ i, (V i →ₗ[K] K) → Option (T i) × ℕ} {budget : I → ℕ}
    (hask : Responds eligible dir ask budget) (ids : List I)
    (cover : ∀ i, i ∈ ids) (x : ∀ i, V i)
    (hx : ∀ i, x i ∈ Submodule.span K (dir i '' eligible i))
    (hne : (Matrix.of fun i => proj i (x i)).det ≠ 0) :
    let f : MultilinearMap K V K :=
      Matrix.detRowAlternating.toMultilinearMap.compLinearMap proj
    let r := replace f dir ask ids (fun i => Sum.inl (x i))
    (Matrix.of fun i => proj i (values dir r.1 i)).det ≠ 0 ∧
    r.2 ≤ (ids.map budget).sum ∧
    ∀ i, ∃ q ∈ eligible i, r.1 i = .inr q := by
  let f : MultilinearMap K V K :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap proj
  obtain ⟨h, hc, ht⟩ := replace_spec f hask ids (fun i => .inl (x i)) hx hne
  exact ⟨h, hc, fun i => ht i (.inl (cover i))⟩

end Multiple

end UMP.Restore
