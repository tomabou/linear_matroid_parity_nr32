import UMP.ShellChainMinor

/-!
# Testing an extension on a single fixed Schur complement

Use one global table containing every option, including competing exits.
Retain the old occupied vertices exactly. A principal minor of the current
Schur complement tests an arbitrary simultaneous extension, even if some
of the appended steps have no exterior contacts.
-/
namespace UMP.Shell.Chain
open Matrix Sum

variable {F U I R : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R]

noncomputable def residual (M : Matrix U U F) (i : I → U) : Matrix U U F :=
  M - M.submatrix id i * (M.submatrix i i)⁻¹ * M.submatrix i id

theorem det_probe (M : Matrix U U F) (i : I → U) (j z : R → U)
    (hi : (M.submatrix i i).det ≠ 0) :
    (M.submatrix (Sum.elim i j) (Sum.elim i z)).det =
      (M.submatrix i i).det * ((residual M i).submatrix j z).det := by
  have h : M.submatrix (Sum.elim i j) (Sum.elim i z) =
      fromBlocks (M.submatrix i i) (M.submatrix i z)
        (M.submatrix j i) (M.submatrix j z) := by
    ext u v
    cases u <;> cases v <;> rfl
  let := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hi)
  rw [h,det_fromBlocks₁₁,invOf_eq_nonsing_inv,residual,submatrix_sub,Pi.sub_apply,Pi.sub_apply,
    submatrix_mul _ _ j id z Function.bijective_id,submatrix_mul _ _ j id id Function.bijective_id]
  rfl

theorem det_union (M : Matrix U U F) (i : I → U) (j : R → U)
    (hi : (M.submatrix i i).det ≠ 0) :
    (M.submatrix (Sum.elim i j) (Sum.elim i j)).det =
      (M.submatrix i i).det * ((residual M i).submatrix j j).det := by
  exact det_probe M i j j hi

variable {K P J Q L B C : Type*} (k : P → K) (t : P → ℕ) [DecidableEq K]
    (A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F)

/-- Select both endpoints of each option and the indicated external vertices. -/
def choose (q : Q → P) (l : L → J) : V Q L → V P J := Sum.map q (Sum.map q l)

/-- The static table keeps all bud names irrespective of selection. -/
def restrict (q : Q → P) (l : L → J) : Matrix (K ⊕ Q ⊕ L) (K ⊕ Q ⊕ L) F :=
  A.submatrix (Sum.map id (Sum.map q l)) (Sum.map id (Sum.map q l))

theorem restrict_expanded (q : Q → P) (l : L → J) :
    (expanded k t A).submatrix (choose q l) (choose q l) =
      expanded (k ∘ q) (t ∘ q) (restrict A q l) := by
  ext u v
  rcases u with p | (p | j) <;> rcases v with r | (r | i) <;> rfl

def combine (Q L B C : Type*) : V Q L ⊕ V B C ≃ V (Q ⊕ B) (L ⊕ C) :=
  (Equiv.sumSumSumComm Q (Q ⊕ L) B (B ⊕ C)).trans
    ((Equiv.refl (Q ⊕ B)).sumCongr (Equiv.sumSumSumComm Q L B C))

theorem combine_choice (q : Q → P) (l : L → J) (b : B → P) (c : C → J) :
    Sum.elim (choose q l) (choose b c) =
      choose (Sum.elim q b) (Sum.elim l c) ∘ combine Q L B C := by
  funext i
  rcases i with (u | (u | u)) | (u | (u | u)) <;> rfl

variable [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (q : Q → P) (l : L → J) (b : B → P) (c : C → J)

theorem append_det
    (h : ((expanded k t A).submatrix (choose q l) (choose q l)).det ≠ 0) :
    (expanded (k ∘ Sum.elim q b) (t ∘ Sum.elim q b)
      (restrict A (Sum.elim q b) (Sum.elim l c))).det =
      ((expanded k t A).submatrix (choose q l) (choose q l)).det *
        ((residual (expanded k t A) (choose q l)).submatrix (choose b c) (choose b c)).det := by
  rw [← det_union _ _ _ h,combine_choice,← submatrix_submatrix,
    det_submatrix_equiv_self,restrict_expanded]

/-- The old occupied positions are not deleted. The next test reads just
a submatrix on new positions. Its success guarantees that no gap or duplicate
was introduced and is equivalent to the terminal test in that case. -/
theorem append_iff
    (h : ((expanded k t A).submatrix (choose q l) (choose q l)).det ≠ 0) :
    ((residual (expanded k t A) (choose q l)).submatrix (choose b c) (choose b c)).det ≠ 0 ↔
      Prefix (k ∘ Sum.elim q b) (t ∘ Sum.elim q b) ∧
      (compressed (k ∘ Sum.elim q b) (t ∘ Sum.elim q b)
        (restrict A (Sum.elim q b) (Sum.elim l c))).det ≠ 0 := by
  rw [← nonsingular_iff,append_det k t A q l b c h,mul_ne_zero_iff]
  exact (and_iff_right h).symm


section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Associativity of Schur elimination including arbitrary reindexing
of the resulting mandatory positions. The proof compares all entries,
including contacts outside the selected support. -/
theorem residual_join (M : Matrix U U F) (i : I → U) (j : R → U) (a : S → U)
    (e : I ⊕ R ≃ S) (he : Sum.elim i j = a ∘ e)
    (hi : (M.submatrix i i).det ≠ 0)
    (hj : ((residual M i).submatrix j j).det ≠ 0) :
    residual (residual M i) j = residual M a := by
  have hu := det_union M i j hi
  rw [he,← submatrix_submatrix,det_submatrix_equiv_self] at hu
  have ha : (M.submatrix a a).det ≠ 0 := hu.trans_ne (mul_ne_zero hi hj)
  let f := (Equiv.sumAssoc I R Unit).symm.trans (e.sumCongr (Equiv.refl Unit))
  have hf (x : U) :
      Sum.elim i (Sum.elim j (fun _ : Unit => x)) = Sum.elim a (fun _ => x) ∘ f := by
    funext v
    rcases v with u | (u | u)
    · exact congrFun he (inl u)
    · exact congrFun he (inr u)
    · rfl
  ext x y
  have h := det_probe M i (Sum.elim j (fun _ : Unit => x)) (Sum.elim j (fun _ => y)) hi
  rw [hf,hf,← submatrix_submatrix,det_submatrix_equiv_self,
    det_probe M a _ _ ha,det_probe (residual M i) j _ _ hj,
    det_unique (n := Unit),det_unique (n := Unit),hu,← mul_assoc] at h
  exact (mul_left_cancel₀ (mul_ne_zero hi hj) h).symm
end

theorem append_update
    (h : ((expanded k t A).submatrix (choose q l) (choose q l)).det ≠ 0)
    (g : ((residual (expanded k t A) (choose q l)).submatrix
      (choose b c) (choose b c)).det ≠ 0) :
    residual (residual (expanded k t A) (choose q l)) (choose b c) =
      residual (expanded k t A) (choose (Sum.elim q b) (Sum.elim l c)) :=
  residual_join _ _ _ _ (combine Q L B C) (combine_choice q l b c) h g

end UMP.Shell.Chain
