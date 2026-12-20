import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Frozen supports, cut parity and the shortest-length equality

All prices below are **doubled** integers. An oriented edge is a pair of named
vertices. The cover conditions assert multiplicity one at every vertex of the
actual support and zero outside it. This rules out loops and overlapping edges.
No coefficient is assumed nonzero merely because a matching exists.
-/

namespace UMP.Frozen

open Finset

variable {V : Type*}

/-- A selected set of original pairs, all mandatory dummy pairs and consumed
singletons. The two coordinates of an edge are its actual endpoints. -/
structure Support (V : Type*) where
  vertices : Finset V
  singles : Finset V
  real : Finset (V × V)
  dummy : Finset (V × V)

/-- Static cut data. A bud can be shared by several cuts. -/
structure Chart (V : Type*) where
  d : ℤ
  level : V → ℤ
  cuts : Finset (Finset V)
  weight : Finset V → ℤ

variable [DecidableEq V]

def hit (H : Finset V) (x : V) : ℤ := if x ∈ H then 1 else 0

abbrev Cross (H : Finset V) (e : V × V) : Prop :=
  ¬ (e.1 ∈ H ↔ e.2 ∈ H)

/-- Number of matching edges with just one endpoint in a cut. -/
def boundary (H : Finset V) (E : Finset (V × V)) : ℤ :=
  ((E.filter (Cross H)).card : ℤ)

def inside (H : Finset V) (e : V × V) : ℤ :=
  if e.1 ∈ H ∧ e.2 ∈ H then 1 else 0

def degree (E : Finset (V × V)) (x : V) : ℤ :=
  ∑ e ∈ E, ((if x = e.1 then (1 : ℤ) else 0) + (if x = e.2 then 1 else 0))

def Support.Covers (S : Support V) : Prop :=
  ∀ x, hit S.singles x + degree S.real x + degree S.dummy x = hit S.vertices x

def Matches (U : Finset V) (M : Finset (V × V)) : Prop :=
  ∀ x, degree M x = hit U x

def endpointSum (E : Finset (V × V)) (a : V → ℤ) : ℤ :=
  ∑ e ∈ E, (a e.1 + a e.2)

theorem boundary_sum (H : Finset V) (E : Finset (V × V)) :
    boundary H E = ∑ e ∈ E, if Cross H e then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  simp [boundary]

theorem boundary_zero {H : Finset V} {E : Finset (V × V)}
    (h : ∀ e ∈ E, ¬ Cross H e) : boundary H E = 0 := by
  rw [boundary_sum]
  exact Finset.sum_eq_zero fun e he => by simp [h e he]

theorem endpoint_cut (E : Finset (V × V)) (H : Finset V) :
    endpointSum E (hit H) = 2 * (∑ e ∈ E, inside H e) + boundary H E := by
  rw [boundary_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases a : e.1 ∈ H <;> by_cases b : e.2 ∈ H <;>
    simp [hit, inside, Cross, a, b]

section Cover

variable [Fintype V]

theorem sum_degree (E : Finset (V × V)) (a : V → ℤ) :
    (∑ x, degree E x * a x) = endpointSum E a := by
  simp only [degree, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

theorem sum_hit (H : Finset V) (a : V → ℤ) :
    (∑ x, hit H x * a x) = ∑ x ∈ H, a x := by
  simp [hit, ite_mul]

/-- Reindex a linear statistic on the matching by the selected original
vertices. This follows from the two independent vertex cover checks. -/
theorem matching_statistic {S : Support V} {M : Finset (V × V)}
    (hs : S.Covers) (hm : Matches S.vertices M) (a : V → ℤ) :
    endpointSum M a = (∑ x ∈ S.singles, a x) +
      endpointSum S.real a + endpointSum S.dummy a := by
  rw [← sum_degree, ← sum_hit S.singles, ← sum_degree, ← sum_degree,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hm x, ← hs x, add_mul, add_mul]

/-- The odd boundary follows from the actual selected endpoints, without any
positivity assumption on the coefficients. -/
theorem odd_boundary {S : Support V} {M : Finset (V × V)}
    (hs : S.Covers) (hm : Matches S.vertices M) (H : Finset V)
    (hsing : ∀ x ∈ S.singles, x ∉ H)
    (hpair : ∀ e ∈ S.real, ¬ Cross H e)
    (hdummy : boundary H S.dummy = 1) :
    ∃ z : ℤ, 0 ≤ z ∧ boundary H M = 2 * z + 1 := by
  have a := matching_statistic hs hm (hit H)
  have b : (∑ x ∈ S.singles, hit H x) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [hit, hsing x hx]
  rw [b, endpoint_cut, endpoint_cut, endpoint_cut, boundary_zero hpair, hdummy] at a
  have nonneg : 0 ≤ boundary H M := Int.natCast_nonneg _
  refine ⟨(∑ e ∈ S.real, inside H e) + (∑ e ∈ S.dummy, inside H e) -
    (∑ e ∈ M, inside H e), ?_, ?_⟩ <;> omega

end Cover

namespace Chart

/-- Deadline of the least common containing node, in terms of the path
weights above it. In particular an empty common path gives the root deadline. -/
def deadline (D : Chart V) (x y : V) : ℤ :=
  D.d - 2 * ∑ H ∈ D.cuts, D.weight H * inside H (x, y)

def price (D : Chart V) (x : V) : ℤ :=
  2 * D.level x - D.d + 2 * ∑ H ∈ D.cuts, D.weight H * hit H x

def dist (D : Chart V) (x y : V) : ℤ :=
  ∑ H ∈ D.cuts, D.weight H * (if Cross H (x, y) then (1 : ℤ) else 0)

def slack (D : Chart V) (e : V × V) : ℤ :=
  D.level e.1 + D.level e.2 - D.deadline e.1 e.2

/-- The local conditions on real, dummy and singleton labels. For a dummy
pair its tip and bud have levels summing to the deadline of the bud owner.
We do not assume the total price identity or a matching boundary identity. -/
structure Admissible (D : Chart V) (S : Support V) : Prop where
  cover : S.Covers
  positive : ∀ H ∈ D.cuts, 0 < D.weight H
  source : ∀ x ∈ S.singles, D.level x = 0
  outside : ∀ H ∈ D.cuts, ∀ x ∈ S.singles, x ∉ H
  no_split : ∀ H ∈ D.cuts, ∀ e ∈ S.real, ¬ Cross H e
  one_split : ∀ H ∈ D.cuts, boundary H S.dummy = 1
  real_levels : ∀ e ∈ S.real, D.slack e = 1
  dummy_levels : ∀ e ∈ S.dummy, D.slack e = 0

variable (D : Chart V)

theorem price_edge (x y : V) :
    D.price x + D.price y = 2 * D.slack (x, y) + 2 * D.dist x y := by
  have common :
      (∑ H ∈ D.cuts, D.weight H * hit H x) +
      (∑ H ∈ D.cuts, D.weight H * hit H y) =
      2 * (∑ H ∈ D.cuts, D.weight H * inside H (x, y)) + D.dist x y := by
    unfold dist
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
      simp [hit, inside, Cross, hx, hy]
    ring
  simp only [price, slack, deadline]
  omega

theorem charge (E : Finset (V × V)) :
    endpointSum E D.price =
      2 * (∑ e ∈ E, D.slack e) + 2 * (∑ H ∈ D.cuts, D.weight H * boundary H E) := by
  unfold endpointSum
  simp_rw [D.price_edge, Finset.sum_add_distrib, ← Finset.mul_sum, dist, boundary_sum]
  simp_rw [Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

theorem source_price {S : Support V} (h : D.Admissible S) {x : V} (hx : x ∈ S.singles) :
    D.price x = -D.d := by
  have a : (∑ H ∈ D.cuts, D.weight H * hit H x) = 0 := by
    exact Finset.sum_eq_zero fun H hH => by simp [hit, h.outside H hH x hx]
  simp [price, a, h.source x hx]

theorem real_charge {S : Support V} (h : D.Admissible S) :
    endpointSum S.real D.price = 2 * (S.real.card : ℤ) := by
  rw [D.charge, Finset.sum_congr rfl h.real_levels]
  have a : (∑ H ∈ D.cuts, D.weight H * boundary H S.real) = 0 :=
    Finset.sum_eq_zero fun H hH => by rw [boundary_zero (h.no_split H hH), mul_zero]
  simp [a]

theorem dummy_charge {S : Support V} (h : D.Admissible S) :
    endpointSum S.dummy D.price = 2 * (∑ H ∈ D.cuts, D.weight H) := by
  rw [D.charge, Finset.sum_eq_zero h.dummy_levels, mul_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun H hH => by rw [h.one_split H hH, mul_one]

section Matching

variable [Fintype V] {D : Chart V} {S : Support V} {M : Finset (V × V)}

/-- Every restored matching has positive odd boundary at each cut. -/
theorem Admissible.boundary_pos (h : D.Admissible S) (hm : Matches S.vertices M)
    {H : Finset V} (hH : H ∈ D.cuts) : 1 ≤ boundary H M := by
  obtain ⟨z, hz, he⟩ := odd_boundary h.cover hm H (h.outside H hH)
    (h.no_split H hH) (h.one_split H hH)
  omega

/-- The whole-support slack equation of §2.5. No division in the
coefficient field is involved, including in characteristic two. -/
theorem Admissible.balance (h : D.Admissible S) (hm : Matches S.vertices M)
    {s : ℕ} (hs : S.singles.card = 2 * s) :
    (S.real.card : ℤ) - s * D.d =
      (∑ e ∈ M, D.slack e) + ∑ H ∈ D.cuts, D.weight H * (boundary H M - 1) := by
  have a := matching_statistic h.cover hm D.price
  have sourceTotal : (∑ x ∈ S.singles, D.price x) = -(2 * (s : ℤ) * D.d) := by
    rw [Finset.sum_congr rfl (fun _ hx => D.source_price h hx), Finset.sum_const, hs]
    simp
  rw [D.charge M, sourceTotal, D.real_charge h, D.dummy_charge h] at a
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [mul_assoc] at a
  omega

/-- Tightness is a property of every selected edge, and exactly one
crossing per cut applies to the whole matching. -/
def Tight (D : Chart V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, D.slack e = 0) ∧ (∀ H ∈ D.cuts, boundary H M = 1)

theorem Admissible.bound_and_equality (h : D.Admissible S) (hm : Matches S.vertices M)
    {s : ℕ} (hs : S.singles.card = 2 * s)
    (hn : ∀ e ∈ M, 0 ≤ D.slack e) :
    s * D.d ≤ (S.real.card : ℤ) ∧
      ((S.real.card : ℤ) = s * D.d ↔ D.Tight M) := by
  have hc : ∀ H ∈ D.cuts, 0 ≤ D.weight H * (boundary H M - 1) :=
    fun H hH => mul_nonneg (h.positive H hH).le (sub_nonneg.mpr (h.boundary_pos hm hH))
  have sa := Finset.sum_nonneg hn
  have sb := Finset.sum_nonneg hc
  have a := h.balance hm hs
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq
    have za := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (by omega)
    have zb := (Finset.sum_eq_zero_iff_of_nonneg hc).mp (by omega)
    refine ⟨za, fun H hH => ?_⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp (zb H hH)).resolve_left (h.positive H hH).ne')
  · rintro ⟨ha, hb⟩
    rw [Finset.sum_eq_zero ha, Finset.sum_eq_zero (fun H hH => by
      rw [hb H hH, sub_self, mul_zero])] at a
    omega

end Matching

theorem Tight.unique_crossing {D : Chart V} {M : Finset (V × V)}
    (hm : D.Tight M) {H : Finset V} (hH : H ∈ D.cuts) :
    ∃! e, e ∈ M ∧ Cross H e := by
  have h := hm.2 H hH
  unfold boundary at h
  have card : (M.filter (Cross H)).card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp card
  refine ⟨e, Finset.mem_filter.mp (by rw [he]; exact mem_singleton_self e), ?_⟩
  intro e' he'
  have h' := Finset.mem_filter.mpr he'
  rwa [he, Finset.mem_singleton] at h'

end Chart

end UMP.Frozen
