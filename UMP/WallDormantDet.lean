import UMP.ShellRestingForced
import UMP.ShellChainMinor

/-! # Simultaneous forced expansion with arbitrary edge weights

Scale both occurrences of each private row index in the unit-edge identity.
This uses no division and works for zero weights, singular residual blocks,
and in characteristic two.
-/

namespace UMP.Shell.Border
open Matrix Sum Finset

variable {F D K U : Type*} [Field F] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

theorem dormant_det (M : Matrix U U F)
    (skew : ∀ i j, M i j = -M j i)
    (e : Marked D K ≃ U)
    (rest : ∀ i j, j ≠ e (bud i) → M (e (inl i)) j = 0) :
    M.det = (∏ i, M (e (inl i)) (e (bud i)) ^ 2) *
      (M.submatrix (e ∘ active) (e ∘ active)).det := by
  let g := (Equiv.sumAssoc D D K).trans e
  let u := e ∘ bud
  let b := g ∘ inl
  let a := e ∘ active
  let C := M.submatrix u u
  let B := M.submatrix b a
  let E := M.submatrix a b
  let A := M.submatrix a a
  let R := fromBlocks (fromBlocks (0 : Matrix D D F) 1 (-1) C) B E A
  let w (i : D) := M (e (inl i)) (e (bud i))
  let d : (D ⊕ D) ⊕ K → F := Sum.elim (Sum.elim w (fun _ => 1)) (fun _ => 1)
  have hb (i j) : B (inl i) j = 0 := rest i (e (active j)) (by simp [active,bud])
  have he (j i) : E j (inl i) = 0 := by
    change M (e (active j)) (e (inl i)) = 0
    rw [skew]
    exact neg_eq_zero.mpr (hb i j)
  have eq : M.submatrix g g = diagonal d * R * diagonal d := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j
    · change M (e (inl i)) (e (inl j)) = _ * 0 * _
      rw [rest i _ (by simp [bud]),mul_zero,zero_mul]
    · change M (e (inl i)) (e (bud j)) = w i * (1 : Matrix D D F) i j * 1
      by_cases same : i = j
      · subst j; simp [w]
      · rw [rest i _ (by simp [bud,Ne.symm same]),one_apply_ne same,mul_zero,zero_mul]
    · change B (inl i) j = w i * B (inl i) j * 1
      rw [hb,mul_zero,zero_mul]
    · change M (e (bud i)) (e (inl j)) = 1 * (-1 : Matrix D D F) i j * w j
      rw [skew,neg_apply,one_mul]
      by_cases same : i = j
      · subst j; simp [w]
      · rw [rest j _ (by simp [bud,same]),one_apply_ne same,neg_zero,zero_mul]
    · change C i j = 1 * C i j * 1
      rw [one_mul,mul_one]
    · change B (inr i) j = 1 * B (inr i) j * 1
      rw [one_mul,mul_one]
    · change E i (inl j) = 1 * E i (inl j) * w j
      rw [he,one_mul,zero_mul]
    · change E i (inr j) = 1 * E i (inr j) * 1
      rw [one_mul,mul_one]
    · change A i j = 1 * A i j * 1
      rw [one_mul,mul_one]
  have scale : (diagonal d).det = ∏ i, w i := by
    simp [det_diagonal,d,Fintype.prod_sum_type]
  have unit : R.det = A.det := Chain.det_forced C B E A hb he
  rw [← det_submatrix_equiv_self g M,eq,det_mul,det_mul,unit,scale,prod_pow,sq]
  exact mul_right_comm _ _ _

end UMP.Shell.Border
