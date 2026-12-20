import UMP.ShellChainMinorAppend

/-!
# Removing dormant slots by a single fixed Schur complement

The compulsory block U may include both defaults and other auxiliary vertices.
For each u add a private anchor with just one edge to u. Replacing an arbitrary
subset I of U takes its anchors together with arbitrary new vertices in X.
The identity preserves determinant values, even for singular probes.
-/
namespace UMP.Shell.Chain.Defaults
open Matrix Sum

variable {U X I K R F : Type*} [Field F] [DecidableEq U]
    [Fintype U] [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
    [DecidableEq R] [Fintype R]

def attach (M : Matrix (U ⊕ X) (U ⊕ X) F) : Matrix ((U ⊕ X) ⊕ U) ((U ⊕ X) ⊕ U) F :=
  let H : Matrix U (U ⊕ X) F := Matrix.of fun i => Sum.elim (fun j => if i = j then 1 else 0)
    (fun _ => 0)
  fromBlocks M (-Hᵀ) H 0

abbrev base (X : Type*) (u : U) : (U ⊕ X) ⊕ U := inl (inl u)

noncomputable def boundary (M : Matrix (U ⊕ X) (U ⊕ X) F) :=
  residual (attach M) (base X)

variable (e : I ⊕ K ≃ U) (x : R → X)

def query : I ⊕ R → (U ⊕ X) ⊕ U := Sum.elim (fun i => inr (e (inl i))) (fun r => inl (inr (x r)))

def keep : K ⊕ R → U ⊕ X := Sum.map (fun k => e (inr k)) x

private def reorder : (I ⊕ I) ⊕ (K ⊕ R) ≃ U ⊕ I ⊕ R where
  toFun := Sum.elim (Sum.elim (fun i => inr (inl i)) (fun i => inl (e (inl i))))
    (Sum.elim (fun k => inl (e (inr k))) (fun r => inr (inr r)))
  invFun := Sum.elim
    (fun u => Sum.map inr inl (e.symm u)) (Sum.elim (fun i => inl (inl i)) (fun r => inr (inr r)))
  left_inv := by rintro ((i|i)|(k|r)) <;> simp
  right_inv := by
    rintro (u|i|r)
    · obtain ⟨i|k, rfl⟩ := e.surjective u <;> simp
    · rfl
    · rfl

/-- No assumption on entries between dormant positions, or between old and
new exits. Only the common empty block has to be nonsingular. -/
theorem substitute (M : Matrix (U ⊕ X) (U ⊕ X) F)
    (h : (M.submatrix inl inl).det ≠ 0) :
    (M.submatrix (keep e x) (keep e x)).det =
      (M.submatrix inl inl).det * ((boundary M).submatrix (query e x) (query e x)).det := by
  change _ = ((attach M).submatrix (base X) (base X)).det * _
  unfold boundary
  rw [← det_union (attach M) (base X) (query e x) h,
    ← det_submatrix_equiv_self (reorder (R := R) e) ((attach M).submatrix (Sum.elim (base X) (query e x)) (Sum.elim (base X) (query e x)))]
  let a : I ⊕ I → (U ⊕ X) ⊕ U := Sum.elim (fun i => inr (e (inl i))) (fun i => base X (e (inl i)))
  let b : K ⊕ R → (U ⊕ X) ⊕ U := fun j => inl (keep e x j)
  let B := (attach M).submatrix a b
  let E := (attach M).submatrix b a
  let C := M.submatrix (fun i : I => inl (e (inl i))) (fun i : I => inl (e (inl i)))
  let D := M.submatrix (keep e x) (keep e x)
  have hab : (attach M).submatrix a a = fromBlocks 0 1 (-1) C := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [a, base, attach, C, one_apply, eq_comm]
  have hb : ∀ i j, B (inl i) j = 0 := by
    rintro i (k|r) <;> simp [B, a, b, keep, attach]
  have he : ∀ j i, E j (inl i) = 0 := by
    rintro (k|r) i <;> simp [E, a, b, keep, attach]
  refine Eq.trans (det_forced C B E D hb he).symm ?_
  rw [← hab]
  congr 1
  ext i j
  rcases i with (i|i)|(k|r) <;> rcases j with (j|j)|(l|s) <;> rfl

end UMP.Shell.Chain.Defaults
