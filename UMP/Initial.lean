import UMP.UnitMinor

/-!
# Singleton independence at the original input

The initial dictionary has the identity basis. Thus the test of a pair
uses the two raw input columns directly. At rank at most three, this
suffices for optimality.
-/

namespace UMP

open Finset Dictionary UnitPhase

variable {F : Type} [Field F] {r n : ℕ}

def rowCross (A : PairMatrix F r n) (j : Fin n) (x y : Fin r) : Prop :=
  A x (j,false) * A y (j,true) ≠ A y (j,false) * A x (j,true)

theorem initial_residual (A : PairMatrix F r n) (j : Fin n) (b : Bool)
    (x : ↥(univ : Finset (Fin r))) :
    residual (initial A) j b x = A x.val (j,b) :=
  congrArg (fun M => M x.val (j,b)) (initial_table A)

theorem singleton_iff (A : PairMatrix F r n) (j : Fin n) :
    Independent A {j} ↔ ∃ x y : Fin r, rowCross A j x y := by
  have a := unit_minor (initial A) (Finset.notMem_empty j)
  simp only [Hit, Root.Cross, initial_residual] at a
  constructor
  · intro h
    obtain ⟨x,y,hn⟩ := a.mp h
    exact ⟨x.val,y.val,hn⟩
  · rintro ⟨x,y,hn⟩
    exact a.mpr ⟨⟨x,mem_univ x⟩,⟨y,mem_univ y⟩,hn⟩

variable {A : PairMatrix F r n}

theorem optimal_singleton {j : Fin n} (hr : r ≤ 3) (hi : Independent A {j}) :
    Optimal A {j} :=
  hi.saturated (by simp; omega)

theorem optimal_empty (h : ∀ j, ¬Independent A {j}) : Optimal A ∅ := by
  refine ⟨independent_empty A, fun t ht => ?_⟩
  by_cases he : t.Nonempty
  · obtain ⟨j,hj⟩ := he
    exact (h j (ht.subset (singleton_subset_iff.mpr hj))).elim
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem optimal_no_cross (h : ∀ j x y, ¬rowCross A j x y) : Optimal A ∅ := by
  apply optimal_empty
  intro i hi
  obtain ⟨x,y,a⟩ := (singleton_iff A i).mp hi
  exact h i x y a

end UMP
