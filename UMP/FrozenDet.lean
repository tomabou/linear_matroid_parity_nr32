import UMP.Frozen
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Applying the cut equation to an actual minor

A selection names both sides of a square submatrix. Each term of the
determinant is converted to a matching on *those* vertices. A nonzero
determinant implies a lower bound on length. At equality, filtering to
tight terms preserves the signed sum and one can mark the unique crossing
of each positive cut independently. No cancellation-free assumption occurs.
-/

namespace UMP.Frozen

open Finset

variable {V ι F : Type*}

structure Selection (V ι : Type*) where
  row : ι → V
  col : ι → V
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  disjoint : ∀ i j, row i ≠ col j

namespace Selection

variable [Fintype ι] [DecidableEq V] (L : Selection V ι)

def vertices : Finset V := (univ.image L.row) ∪ (univ.image L.col)

def edge (σ : Equiv.Perm ι) (i : ι) : V × V := (L.row (σ i), L.col i)

def edges (σ : Equiv.Perm ι) : Finset (V × V) := univ.image (L.edge σ)

omit [Fintype ι] [DecidableEq V] in
theorem edge_inj (σ : Equiv.Perm ι) : Function.Injective (L.edge σ) := by
  intro i j he
  exact L.col_injective (congrArg Prod.snd he)

theorem sum_image_hit (u : ι → V) (hu : Function.Injective u) (x : V) :
    (∑ i, if x = u i then (1 : ℤ) else 0) = hit (univ.image u) x := by
  have a := Finset.sum_image (s := (univ : Finset ι))
    (f := fun y => if x = y then (1 : ℤ) else 0) (g := u) hu.injOn
  rw [← a]
  simp [hit]

theorem matches_vertices (σ : Equiv.Perm ι) : Matches L.vertices (L.edges σ) := by
  intro x
  rw [degree, edges, Finset.sum_image (L.edge_inj σ).injOn, Finset.sum_add_distrib]
  change (∑ i, if x = L.row (σ i) then (1 : ℤ) else 0) +
    (∑ i, if x = L.col i then (1 : ℤ) else 0) = _
  rw [Equiv.sum_comp σ (fun i => if x = L.row i then (1 : ℤ) else 0),
    sum_image_hit L.row L.row_injective, sum_image_hit L.col L.col_injective]
  have disj : x ∈ univ.image L.row → x ∉ univ.image L.col := by
    intro a b
    obtain ⟨i, _, rfl⟩ := mem_image.mp a
    obtain ⟨j, _, h⟩ := mem_image.mp b
    exact L.disjoint i j h.symm
  by_cases h : x ∈ univ.image L.row
  · simp [hit, vertices, h, disj h]
  · simp [hit, vertices, h]

variable [DecidableEq ι] [CommRing F]

def minor (A : V → V → F) : Matrix ι ι F :=
  Matrix.of fun i j => A (L.row i) (L.col j)

def term (A : V → V → F) (σ : Equiv.Perm ι) : F :=
  ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, A (L.row (σ i)) (L.col i)

omit [DecidableEq V] in
theorem det_sum (A : V → V → F) : (L.minor A).det = ∑ σ, L.term A σ := by
  rw [Matrix.det_apply']
  rfl

theorem term_nonzero {A : V → V → F} {σ : Equiv.Perm ι} (ht : L.term A σ ≠ 0)
    {e : V × V} (he : e ∈ L.edges σ) : A e.1 e.2 ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  intro h
  have z : (∏ j, A (L.row (σ j)) (L.col j)) = 0 :=
    Finset.prod_eq_zero (mem_univ i) h
  exact ht (by rw [term, z, mul_zero])

omit [DecidableEq ι] in
/-- The product of crossing marks is a single actual linear evaluation
whenever this permutation crosses the given cut once. -/
theorem mark_one (σ : Equiv.Perm ι) (H : Finset V) (z : V × V → F)
    (h : boundary H (L.edges σ) = 1) :
    (∏ i, if Cross H (L.edge σ i) then z (L.edge σ i) else 1) =
      ∑ e ∈ (L.edges σ).filter (Cross H), z e := by
  unfold boundary at h
  have card : ((L.edges σ).filter (Cross H)).card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp card
  have a := Finset.prod_image (s := (univ : Finset ι)) (g := L.edge σ)
    (f := fun e => if Cross H e then z e else 1) (L.edge_inj σ).injOn
  rw [← a, ← Finset.prod_filter]
  change (∏ e ∈ (L.edges σ).filter (Cross H), z e) = _
  simp [he]

end Selection

namespace Chart

variable [DecidableEq V] (D : Chart V)

/-- Static edge inequality. Entries may belong to any commutative ring. -/
def Feasible [Zero F] (A : V → V → F) : Prop :=
  ∀ x y, A x y ≠ 0 → 0 ≤ D.slack (x, y)

def keepTight [Zero F] (A : V → V → F) (x y : V) : F :=
  if D.slack (x, y) = 0 then A x y else 0

/-- Insert independent scalar marks on each crossing edge in all cuts. -/
def mark [CommRing F] (z : Finset V → V × V → F) (A : V → V → F) (x y : V) : F :=
  (∏ H ∈ D.cuts, if Cross H (x, y) then z H (x, y) else 1) * A x y

variable [Fintype V] [Fintype ι] [DecidableEq ι] [CommRing F]
  {D : Chart V} {S : Support V} {L : Selection V ι} {A : V → V → F} {s : ℕ}

theorem Admissible.term_equality (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    {σ : Equiv.Perm ι} (ht : L.term A σ ≠ 0) :
    s * D.d ≤ (S.real.card : ℤ) ∧
      ((S.real.card : ℤ) = s * D.d ↔ D.Tight (L.edges σ)) := by
  have cover : Matches S.vertices (L.edges σ) := hL ▸ L.matches_vertices σ
  apply h.bound_and_equality cover hs
  intro e he
  exact hA e.1 e.2 (L.term_nonzero ht he)

theorem Admissible.det_bound (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hn : (L.minor A).det ≠ 0) : s * D.d ≤ (S.real.card : ℤ) := by
  rw [L.det_sum] at hn
  obtain ⟨σ, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact (h.term_equality hA hL hs ht).1

/-- Non-tight contacts can be erased from a shortest minor, with all
signed cancellations intact. This also holds when the determinant vanishes. -/
theorem Admissible.det_keepTight (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d) :
    (L.minor (D.keepTight A)).det = (L.minor A).det := by
  rw [L.det_sum, L.det_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases ht : L.term (D.keepTight A) σ ≠ 0 ∨ L.term A σ ≠ 0
  · have te : ∀ i, D.slack (L.edge σ i) = 0 := by
      intro i
      have he : L.edge σ i ∈ L.edges σ := mem_image_of_mem _ (mem_univ i)
      rcases ht with h1 | h2
      · by_contra bad
        apply L.term_nonzero h1 he
        exact ite_eq_right bad
      · exact ((h.term_equality hA hL hs h2).2.mp hlen).1 _ he
    unfold Selection.term
    congr 1
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (te i)
  · simp only [not_or, not_not] at ht
    exact ht.1.trans ht.2.symm

/-- One-crossing factorization of the signed polynomial response, as an
identity for arbitrary marks. Each displayed inner sum is over a singleton
for every term with nonzero coefficient. -/
theorem Admissible.det_mark (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d) (z : Finset V → V × V → F) :
    (L.minor (D.mark z A)).det =
      ∑ σ : Equiv.Perm ι, (∏ H ∈ D.cuts,
        ∑ e ∈ (L.edges σ).filter (Cross H), z H e) * L.term A σ := by
  rw [L.det_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : L.term (D.mark z A) σ =
      (∏ H ∈ D.cuts, ∏ i, if Cross H (L.edge σ i) then z H (L.edge σ i) else 1) *
        L.term A σ := by
    unfold Selection.term mark Selection.edge
    rw [Finset.prod_mul_distrib, Finset.prod_comm, mul_left_comm]
  rw [a]
  by_cases ht : L.term A σ = 0
  · simp [ht]
  have t := (h.term_equality hA hL hs ht).2.mp hlen
  congr 1
  exact Finset.prod_congr rfl fun H hH => L.mark_one σ H (z H) (t.2 H hH)

end Chart

end UMP.Frozen
