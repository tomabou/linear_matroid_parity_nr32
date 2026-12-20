import UMP.ProfileFreeze
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
# The fresh-variable tests at the root, §§6.1, 6.6–6.7

The coefficient field K can already contain the fractions from all earlier
levels. Every final choice has its own indeterminate. In particular the
criterion below applies when several choices share one physical coefficient
row. The quadratic identity is proved without division by two.
-/

namespace UMP.Root
open UMP.Profile MvPolynomial

section Sums
variable {R A : Type*} [CommRing A]

/-- Assemble the mixed products from diagonal and unordered-pair identities. -/
theorem products_of_sums (a b c d : R → A)
    (diag : ∀ i, a i * d i = b i * c i)
    (cross : ∀ i j, a i * d j + d i * a j = b i * c j + c i * b j)
    (s : Finset R) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, d i) = (∑ i ∈ s, b i) * (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have mixed := Finset.sum_congr (rfl : s = s) (fun j _ => cross i j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at mixed
    simp only [Finset.sum_insert hi]
    calc
      _ = a i * d i + (a i * (∑ j ∈ s, d j) + d i * (∑ j ∈ s, a j)) +
            (∑ j ∈ s, a j) * (∑ j ∈ s, d j) := by ring
      _ = _ := by rw [diag, mixed, ih]; ring

end Sums

variable {K R S : Type*} [Field K] [Fintype R]

/-- A target with its formal final variables. -/
noncomputable def ray (row : R → S → K) (c : R → K) (i : S) : MvPolynomial R K :=
  ∑ e, X e * C (c e * row e i)

/-- A test at a strictly earlier level has no final variables. -/
noncomputable def earlier (v : S → K) (i : S) : MvPolynomial R K := C (v i)

/-- A nonzero exterior product, expressed as one nonzero coordinate minor. -/
def Independent {A : Type*} [Mul A] (u v : S → A) : Prop :=
  ∃ i j, u i * v j ≠ u j * v i

omit [Fintype R] in
theorem independent_iff (u v : S → K) :
    Independent u v ↔ ¬Parallel u v := by
  simp only [Independent, Parallel, not_forall]

theorem ray_eval (row : R → S → K) (c x : R → K) (i : S) :
    eval x (ray row c i) = response (RingHom.id K) row c x i := by
  simp [ray, response, combination, map_sum, mul_assoc]

theorem ray_unit [DecidableEq R] (row : R → S → K) (c : R → K) (r : R) (i : S) :
    eval (fun a => if a = r then 1 else 0) (ray row c i) = c r * row r i := by
  rw [ray_eval, response_unit]
  rfl

/-- Specialization to two selected final choices. The evaluation is used
only to prove nonvanishing of a polynomial. -/
theorem ray_pair [DecidableEq R] (row : R → S → K) (c : R → K) (e f : R) (i : S) :
    eval (fun a => (if a = e then 1 else 0) + (if a = f then 1 else 0))
      (ray row c i) = c e * row e i + c f * row f i := by
  simp [ray, map_sum, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Liveness is exactly existence of a nonzero contributing row. -/
theorem ray_eq_zero (row : R → S → K) (c : R → K) :
    ray row c = 0 ↔ ∀ e, row e ≠ 0 → c e = 0 := by
  constructor
  · intro hz
    apply (response_zero_iff (RingHom.id K) row c).mp
    intro x
    funext i
    rw [← ray_eval, hz]
    simp
  · intro h
    funext i
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : row e = 0
    · simp [he]
    · simp [h e he]

/-- At unequal ages a single contributing earlier witness suffices. -/
theorem unequal_age (row : R → S → K) (c : R → K) (v : S → K) :
    Independent (ray row c) (earlier v) ↔
      ∃ e, c e ≠ 0 ∧ Independent (row e) v := by
  classical
  constructor
  · rintro ⟨i,j,hij⟩
    by_contra h
    apply hij
    unfold ray earlier
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : c e = 0
    · simp [he]
    have hp : Parallel (row e) v := by
      by_contra hn
      exact h ⟨e,he,(independent_iff _ _).mpr hn⟩
    rw [mul_assoc, ← map_mul, mul_assoc (c e), hp i j, ← mul_assoc (c e), map_mul,
      ← mul_assoc]
  · rintro ⟨e,he,i,j,hij⟩
    refine ⟨i,j,fun h => hij ?_⟩
    have h' := congrArg (eval (fun a => if a = e then (1 : K) else 0)) h
    rw [map_mul, map_mul, ray_unit, ray_unit, earlier, earlier, eval_C,
      eval_C, mul_assoc, mul_assoc] at h'
    exact mul_left_cancel₀ he h'

omit [Fintype R] in
/-- The two orders of distinct final choices contribute one signed minor. -/
theorem mixed_identity (row : R → S → K) (c d : R → K) (e f : R) (i j : S) :
    (X e * C (c e * row e i)) * (X f * C (d f * row f j)) +
    (X e * C (d e * row e j)) * (X f * C (c f * row f i)) -
    ((X e * C (c e * row e j)) * (X f * C (d f * row f i)) +
    (X e * C (d e * row e i)) * (X f * C (c f * row f j))) =
    X e * X f * C ((c e * d f - c f * d e) *
      (row e i * row f j - row e j * row f i)) := by
  simp only [map_mul, map_sub]
  ring

/-- Equal-age independence is equivalent to a nonzero two-column minor on
two earlier rays which are themselves independent. -/
theorem equal_age (row : R → S → K) (c d : R → K) :
    Independent (ray row c) (ray row d) ↔
      ∃ e f, c e * d f ≠ c f * d e ∧ Independent (row e) (row f) := by
  classical
  constructor
  · rintro ⟨i,j,hij⟩
    by_contra h
    apply hij
    unfold ray
    apply products_of_sums
    · intro e
      simp only [map_mul]
      ring
    · intro e f
      apply sub_eq_zero.mp
      rw [mixed_identity]
      by_cases he : c e * d f = c f * d e
      · simp [he]
      have hr : row e i * row f j = row e j * row f i := by
        by_contra hn
        exact h ⟨e,f,he,i,j,hn⟩
      simp [hr]
  · rintro ⟨e,f,hef,i,j,hij⟩
    refine ⟨i,j,?_⟩
    intro h
    have h' := congrArg (eval (fun a =>
      (if a = e then (1 : K) else 0) + (if a = f then 1 else 0))) h
    rw [map_mul, map_mul, ray_pair, ray_pair, ray_pair, ray_pair] at h'
    apply mul_ne_zero (sub_ne_zero.mpr hef) (sub_ne_zero.mpr hij)
    calc
      _ = (c e * row e i + c f * row f i) * (d e * row e j + d f * row f j) -
          (c e * row e j + c f * row f j) * (d e * row e i + d f * row f i) := by ring
      _ = 0 := sub_eq_zero.mpr h'

end UMP.Root
