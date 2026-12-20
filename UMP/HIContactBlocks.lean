import UMP.HIContactGrade
import UMP.HIHitFree

/-!
# Exact rectangular tests by grade

Extra singleton rows can be chosen after grading: they lie outside every
positive cut. The two rectangular kernels each split along the same grades.
-/

namespace UMP.Frozen.Chart
open Finset
variable {V F : Type*} [DecidableEq V] {D : Chart V} {U S : Finset V}

theorem grade_union (base : V → Bool) (outside : ∀ H ∈ D.cuts, ∀ z ∈ S, z ∉ H) :
    D.grade base (U ∪ S) = D.grade base U := by
  have eq : D.offset base (U ∪ S) = D.offset base U := by
    funext z
    unfold offset
    refine sum_congr rfl fun H hh => ?_
    have count : excess base (U ∪ S) H = excess base U H := by
      symm
      apply sum_subset subset_union_left
      intro x hx no
      have out := outside H hh x ((mem_union.mp hx).resolve_left no)
      simp [hit,out]
    rw [count]
  funext z
  rw [grade,grade,eq]

theorem byGrade_union [Zero F] (base : V → Bool) (A : V → V → F)
    (outside : ∀ H ∈ D.cuts, ∀ z ∈ S, z ∉ H) :
    D.byGrade base (U ∪ S) A = D.byGrade base U A := by
  funext a b
  rw [byGrade,byGrade,grade_union base outside]

end UMP.Frozen.Chart

namespace UMP.HI.Peel
open Finset
variable {V F : Type} [DecidableEq V] [Field F] {B : V → V → F}
  {R C : Finset V} {g : V → ℤ}

def Graded (B : V → V → F) (g : V → ℤ) : Prop :=
  ∀ x y, B x y ≠ 0 → g x = g y

def BlockFree (B : V → V → F) (g : V → ℤ) (R C : Finset V) : Prop :=
  ∀ l ∈ C.image g, Free B (R.filter fun z => g z = l) (C.filter fun z => g z = l)

theorem Graded.blocks (h : Graded B g) : Free B R C ↔ BlockFree B g R C := by
  constructor
  · intro free l _ f eq
    apply free.subset (filter_subset _ _)
    intro x hx
    by_cases e : g x = l
    · exact eq x (mem_filter.mpr ⟨hx,e⟩)
    apply sum_eq_zero
    intro y hy
    have zero : B x y = 0 := by
      by_contra nz
      exact e ((h x y nz).trans (mem_filter.mp hy).2)
    rw [zero,mul_zero]
  · intro blocks f eq y hy
    refine blocks (g y) (mem_image_of_mem _ hy) f ?_ y (mem_filter.mpr ⟨hy,rfl⟩)
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    rw [sum_subset (filter_subset _ _) _]
    · exact eq x m
    intro z hz no
    have zero : B x z = 0 := by
      by_contra nz
      exact no (mem_filter.mpr ⟨hz,(h x z nz).symm.trans e⟩)
    rw [zero,mul_zero]

omit [DecidableEq V] in
theorem Graded.transpose (h : Graded B g) : Graded (fun x y => B y x) g :=
  fun x y nz => (h y x nz).symm

end UMP.HI.Peel
