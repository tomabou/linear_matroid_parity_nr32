import UMP.HIContactGrade

/-! # A graded triangular inequality on the entire numerical table -/

namespace UMP.Frozen.Chart
open Finset
variable {V F : Type} [DecidableEq V] {D : Chart V} {b : V → Bool}
  {U : Finset V}

/-- The surplus of each cut has absolute value one on a hit. -/
structure Oriented (D : Chart V) (b : V → Bool) (U : Finset V) : Prop where
  pos : ∀ H ∈ D.cuts, 0 < D.weight H
  sign : ∀ H ∈ D.cuts, excess b U H = 1 ∨ excess b U H = -1

theorem Oriented.offset_le (h : D.Oriented b U) (x y : V) :
    D.offset b U x - D.offset b U y ≤ D.dist x y := by
  rw [offset,offset,← sum_sub_distrib,dist]
  refine sum_le_sum fun H m => ?_
  have pos := h.pos H m
  rcases h.sign H m with e|e <;> by_cases a : x ∈ H <;> by_cases c : y ∈ H <;>
    simp [hit,Cross,e,a,c] <;> omega

theorem Oriented.row (h : D.Oriented b U) {x : V} (side : b x = true) :
    2 * D.level x - D.d ≤ D.grade b U x := by
  have le : D.offset b U x ≤ ∑ H ∈ D.cuts, D.weight H * hit H x := by
    apply sum_le_sum
    intro H m
    have pos := h.pos H m
    rcases h.sign H m with e|e <;> by_cases a : x ∈ H <;>
      simp [hit,e,a]
    omega
  simp only [grade,side,↓reduceIte,price]
  omega

theorem grade_source {x : V} (side : b x = true) (level : D.level x = 0)
    (out : ∀ H ∈ D.cuts, x ∉ H) : D.grade b U x = -D.d := by
  have off : D.offset b U x = 0 := sum_eq_zero fun H m => by simp [hit,out H m]
  have z : ∑ H ∈ D.cuts, D.weight H * hit H x = 0 :=
    sum_eq_zero fun H m => by simp [hit,out H m]
  simp [grade,side,off,price,z,level]

theorem Oriented.order [Zero F] {A : V → V → F} (h : D.Oriented b U)
    (feas : D.Feasible A) (bi : ∀ x y, A x y ≠ 0 → b x = true ∧ b y = false)
    (x y : V) (e : A x y ≠ 0) : D.grade b U y ≤ D.grade b U x := by
  obtain ⟨r,c⟩ := bi x y e
  have le := h.offset_le x y
  have sum := D.price_edge x y
  have hz := feas x y e
  simp only [grade,r,c,Bool.false_eq_true,↓reduceIte]
  omega

end UMP.Frozen.Chart

namespace UMP.Frozen.Selection
open Finset
variable {V ι : Type} [DecidableEq V] [Fintype ι]

/-- A grade-preserving reference matching balances every upper segment. -/
theorem upper_count (L : Selection V ι) (σ : Equiv.Perm ι) {g : V → ℤ}
    (eq : ∀ i, g (L.row (σ i)) = g (L.col i)) (a : ℤ) :
    ((univ.image L.row).filter fun z => a < g z).card =
      ((univ.image L.col).filter fun z => a < g z).card := by
  rw [filter_image,filter_image,card_image_of_injective _ L.row_injective,
    card_image_of_injective _ L.col_injective]
  apply card_bij' (fun i _ => σ.symm i) (fun j _ => σ j)
  · intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [← eq,σ.apply_symm_apply]; exact (mem_filter.mp m).2⟩
  · intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp m).2⟩
  · exact fun i _ => σ.apply_symm_apply i
  · exact fun i _ => σ.symm_apply_apply i

end UMP.Frozen.Selection
