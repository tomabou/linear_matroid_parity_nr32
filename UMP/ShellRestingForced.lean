import UMP.ShellResting

/-! # Simultaneous forced removal without computing a default inverse -/
namespace UMP.Shell.Border
open Matrix Sum Finset
variable {F D K U : Type*} [Field F] [DecidableEq D] [Fintype D]
    [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

abbrev Marked (D K : Type*) := D ⊕ D ⊕ K
abbrev bud (i : D) : Marked D K := inr (inl i)
abbrev active (k : K) : Marked D K := inr (inr k)

def flip (D K : Type*) : Equiv.Perm (Marked D K) :=
  (Equiv.sumAssoc _ _ _).symm.trans (((Equiv.sumComm _ _).sumCongr
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

/-- Both diagonal blocks arise from the same forced edges. -/
theorem dormant_iff (M : Matrix (Marked D K) (Marked D K) F)
    (skew : ∀ i j, M i j = -M j i)
    (rest : ∀ i j, j ≠ bud i → M (inl i) j = 0) :
    M.det ≠ 0 ↔ (∀ i, M (inl i) (bud i) ≠ 0) ∧
      (M.submatrix active active).det ≠ 0 := by
  let w (i : D) := M (inl i) (bud i)
  let A := M.submatrix active active
  let L := M.submatrix (fun x : D ⊕ K => inr x) bud
  let B := M.submatrix bud active
  have eq : M.submatrix id (flip D K) =
      fromBlocks (diagonal w) 0 L (fromBlocks (diagonal fun i => -w i) B 0 A) := by
    ext u v
    rcases u with i|i|k <;> rcases v with j|j|l
    · change M (inl i) (bud j) = diagonal w i j
      by_cases e : i = j
      · subst j; simp [w]
      · rw [diagonal_apply_ne _ e]
        exact rest _ _ (by simp [bud,Ne.symm e])
    · exact rest _ _ (by simp [flip,bud])
    · exact rest _ _ (by simp [flip,bud])
    · rfl
    · change M (bud i) (inl j) = diagonal (fun i => -w i) i j
      rw [skew]
      by_cases e : i = j
      · subst j; simp [w]
      · rw [diagonal_apply_ne _ e,rest _ _ (by simp [bud,e]),neg_zero]
    · rfl
    · rfl
    · change M (active k) (inl j) = 0
      rw [skew,rest _ _ (by simp [bud,active]),neg_zero]
    · rfl
  have nz : ((Equiv.Perm.sign (flip D K) : ℤ) : F) ≠ 0 :=
    ((Equiv.Perm.sign (flip D K)).isUnit.map (Int.castRingHom F)).ne_zero
  have perm : (M.submatrix id (flip D K)).det ≠ 0 ↔ M.det ≠ 0 := by
    rw [det_permute',mul_ne_zero_iff,and_iff_right nz]
  rw [← perm,eq,
    det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁]
  simp [det_diagonal,prod_ne_zero_iff,w,A]


/-- A nonzero reference minor calibrates all forced coefficients. The
reference may have a different dimension. No inverse of it is taken. -/
theorem dormant_reference (M : Matrix (Marked D K) (Marked D K) F)
    (skew : ∀ i j, M i j = -M j i)
    (rest : ∀ i j, j ≠ bud i → M (inl i) j = 0)
    (ref : Matrix U U F) (nz : ref.det ≠ 0)
    (slot : D → U) (same : ∀ i j, ref (slot i) j ≠ 0 → M (inl i) (bud i) ≠ 0) :
    M.det ≠ 0 ↔ (M.submatrix active active).det ≠ 0 := by
  have coeff (i : D) : M (inl i) (bud i) ≠ 0 := by
    by_contra bad
    exact nz (det_eq_zero_of_row_eq_zero (slot i) fun j =>
      not_not.mp (fun h => same i j h bad))
  exact (dormant_iff M skew rest).trans (and_iff_right coeff)

/-- Drop any family of forced resting slots after simultaneous reindexing. -/
theorem dormant_reindex (M : Matrix U U F)
    (skew : ∀ i j, M i j = -M j i)
    (e : Marked D K ≃ U)
    (rest : ∀ i j, j ≠ e (bud i) → M (e (inl i)) j = 0) :
    M.det ≠ 0 ↔ (∀ i, M (e (inl i)) (e (bud i)) ≠ 0) ∧
      (M.submatrix (e ∘ active) (e ∘ active)).det ≠ 0 := by
  have h := dormant_iff (M.submatrix e e) (fun i j => skew _ _)
    (fun i j ne => rest i _ (fun eq => ne (e.injective eq)))
  rw [det_submatrix_equiv_self,submatrix_submatrix] at h
  exact h

end UMP.Shell.Border
