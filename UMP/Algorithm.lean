import UMP.Layered
import UMP.DedupRoute

/-!
# The finite-field solver with original pair labels

The fixed alphabet is selected once, independently of the dimensions.
The implementation computes on distinct ordered pairs. Its trace, answer
and determinant certificates below are statements about the input matrix.
Only the preprocessing charge is included here. The numerical search
still enumerates potentially large layers.
-/

namespace UMP.Algorithm
open Dictionary Dedup Finset
open scoped Real
variable {F : Type} [Field F] [DecidableEq F] {q r n : ℕ}

def run (σ : F ≃ Fin q) (A : PairMatrix F r n) :=
  let c := compression σ A
  let z := Layered.run c.reduced
  (z.1.map c.lift, c.lift z.2)

def solve (σ : F ≃ Fin q) (A : PairMatrix F r n) : Selection n := (run σ A).2

theorem route (σ : F ≃ Fin q) (A : PairMatrix F r n) :
    Route A ∅ (run σ A).1 (solve σ A) :=
  ((compression σ A).from_empty (Layered.route _)).1

theorem optimal (σ : F ≃ Fin q) (A : PairMatrix F r n) : Optimal A (solve σ A) :=
  (route σ A).optimal

theorem verified (σ : F ≃ Fin q) (A : PairMatrix F r n) :
    let c := compression σ A
    let path := (run σ A).1
    let s := solve σ A
    Optimal A s ∧ path.length = s.card ∧
    (∃ W, Execution A ∅ univ path s W ∧ PivotOK (initial A) s W ∧
      (univ \ W).card = 2 * path.length) ∧
    lengths ∅ path = lengths ∅ (Layered.run c.reduced).1 ∧
    (Layered.late c.reduced).1.length ≤ r.sqrt ∧
    (∀ q ∈ Icc 1 r, q * lengths ∅ path q ≤ r) ∧
    (∑ i ∈ Icc 1 r, (lengths ∅ path i : ℝ) ≤ r * (1 + Real.log r)) ∧
    (0 < r →
      work σ A (Layered.solve c.reduced) ≤ (q+8)*(2*n)*r ∧
      ∑ d ∈ Cost.short r, √(1 + (Cost.multiplicity r (lengths ∅ path) d : ℝ)) ≤
      3 * √(r:ℝ) * (1 + Real.log r)) := by
  have h := route σ A
  obtain ⟨W,he⟩ := (from_input A _ _).mp h
  have hd := h.deficit (comparison A)
  exact ⟨h.optimal,by simpa using h.length.symm,⟨W,he,he.cumulative (initial A)⟩,
    ((compression σ A).from_empty (Layered.route _)).2.1,(Layered.long_count _).2,
    hd,h.weighted,fun hr => ⟨work_bound σ A hr _,Cost.root_sum_bound hr hd⟩⟩

theorem uniform_correct (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ σ : F ≃ Fin (Fintype.card F), ∀ r n : ℕ, ∀ A : PairMatrix F r n,
      Optimal A (solve σ A) ∧
      (Admissible A →
        r ≤ 2 * count σ A ∧
        2 * count σ A ≤ min (2*n) (2 * Fintype.card F ^ (2*r))) := by
  refine ⟨Fintype.equivFin F,fun r n A => ⟨optimal _ A,?_⟩⟩
  exact (compression _ A).size_bounds

end UMP.Algorithm
