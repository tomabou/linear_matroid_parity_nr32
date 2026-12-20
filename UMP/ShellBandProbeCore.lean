import UMP.ShellBandCount
import UMP.ShellBorder
import Mathlib.Tactic.LinearCombination

/-! # One-row and two-row tests on complementary levels

The width bound concerns physical positions. A pair of rows of an
invertible matrix admits a nonzero two-column minor even when some
permutation terms cancel.
-/

namespace UMP.Shell.Chain.Probe
open Matrix Finset

variable {F X : Type*} [Field F] [Fintype X] [DecidableEq X]
    {M : Matrix X X F} {g : X → ℕ} {d b : ℕ}

def minor (M : Matrix X X F) (r t x y : X) :=
  M r x * M t y - M r y * M t x

theorem row_ne (nz : M.det ≠ 0) (r : X) : ∃ x, M r x ≠ 0 := by
  by_contra! zero
  exact nz (det_eq_zero_of_row_eq_zero r zero)

theorem rows_ne (nz : M.det ≠ 0) {r t : X} (diff : r ≠ t) :
    ∃ x y, minor M r t x y ≠ 0 := by
  obtain ⟨x,nx⟩ := row_ne nz r
  by_contra! all
  have equal : M r x • Pi.single t (1 : F) = M t x • Pi.single r (1 : F) := by
    apply vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
    funext y
    simpa [vecMul,dotProduct,Pi.single_apply,smul_eq_mul,mul_comm (M t x)] using
      sub_eq_zero.mp (all x y)
  simpa [Pi.single_apply,diff.symm,nx] using congrFun equal t

omit [Fintype X] [DecidableEq X] in
theorem minor_grades (tight : Complementary d g M) {r t x y : X}
    (gr : g r = b) (gt : g t = b) (nz : minor M r t x y ≠ 0) :
    x ≠ y ∧ g x + b = d ∧ g y + b = d := by
  have hit (z) (ne : M r z ≠ 0 ∨ M t z ≠ 0) : g z + b = d := by
    rcases ne with n|n <;> have := tight _ _ n <;> omega
  refine ⟨fun e => nz (by simp [minor,e]),hit x ?_,hit y ?_⟩
  · by_contra! bad
    simp [minor,bad] at nz
  · by_contra! bad
    simp [minor,bad] at nz

def atGrade (g : X → ℕ) (b : ℕ) : Finset X :=
  univ.filter (fun x => g x = b)

omit [DecidableEq X] in
@[simp] theorem mem_grade {x : X} : x ∈ atGrade g b ↔ g x = b := by simp [atGrade]

omit [DecidableEq X] in
private theorem one {x : X} (gx : g x = b) (cnt : (atGrade g b).card = 1) :
    atGrade g b = {x} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_grade.mpr gx))
    (by simp [cnt])).symm

private theorem two {x y : X} (gx : g x = b) (gy : g y = b) (ne : x ≠ y)
    (cnt : (atGrade g b).card = 2) : atGrade g b = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,gx,gy]
  · simp [cnt,ne]

variable {z : X → F}

omit [DecidableEq X] in
private theorem restrict_row (tight : Complementary d g M) (ker : M *ᵥ z = 0)
    (r : X) (sum : g r + b = d) :
    ∑ x ∈ atGrade g b, M r x * z x = 0 := by
  rw [sum_subset (subset_univ _) (by
    intro x _ nx
    have zero : M r x = 0 := by
      by_contra ne
      exact nx (mem_grade.mpr (by have := tight _ _ ne; omega))
    rw [zero,zero_mul])]
  exact congrFun ker r

omit [DecidableEq X] in
theorem single_zero (tight : Complementary d g M) (ker : M *ᵥ z = 0)
    {r x : X} (gx : g x = b) (cnt : (atGrade g b).card = 1) (nz : M r x ≠ 0) :
    ∀ u, g u = b → z u = 0 := by
  have test := restrict_row tight ker r (b := b) (by have := tight _ _ nz; omega)
  rw [one gx cnt,sum_singleton] at test
  intro u gu
  have same : u = x := card_le_one.mp cnt.le _ (mem_grade.mpr gu) _ (mem_grade.mpr gx)
  exact same.symm ▸ (mul_eq_zero.mp test).resolve_left nz

theorem double_zero (tight : Complementary d g M) (ker : M *ᵥ z = 0)
    {r t x y : X} (gr : g r + b = d) (gt : g t + b = d)
    (gx : g x = b) (gy : g y = b) (cnt : (atGrade g b).card = 2)
    (nz : minor M r t x y ≠ 0) :
    ∀ u, g u = b → z u = 0 := by
  have ne : x ≠ y := fun e => nz (by simp [minor,e])
  have eq := two gx gy ne cnt
  have left := restrict_row tight ker r gr
  have right := restrict_row tight ker t gt
  rw [eq,sum_pair ne] at left right
  intro u gu
  have mu : u ∈ atGrade g b := mem_grade.mpr gu
  rw [eq,mem_insert,mem_singleton] at mu
  suffices h : minor M r t x y * z u = 0 from (mul_eq_zero.mp h).resolve_left nz
  unfold minor
  rcases mu with rfl|rfl
  · linear_combination M t y * left - M r y * right
  · linear_combination M r x * right - M t x * left

end UMP.Shell.Chain.Probe
