import UMP.ShellBorderLocal

/-!
# Simultaneous rectangular contraction, including unpaired exterior positions

Different groups may have different sizes. The rectangular map is block
diagonal with zero rows on the exterior. The frame columns are the full,
signed cofactor vectors, together with one identity column per exterior
position. The proof also covers empty blocks and singular candidates.
-/
namespace UMP.Shell.Border
open Matrix Finset Sum

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {E : Type*} [Fintype E] [DecidableEq E]

abbrev Rows {I : Type*} (C : I → Type*) (E : Type*) := (Σ i, Option (C i)) ⊕ E

variable (A : ∀ i, Matrix (Option (C i)) (C i) F)

/-- Rectangular blocks and the zero exterior rows. -/
def blocks (E : Type*) : Matrix (Rows C E) (Sigma C) F :=
  Matrix.of fun u j => Sum.elim (fun v => (blockDiagonal' A) v j) (fun _ => 0) u

/-- A cofactor for each group and the exterior identity. -/
noncomputable def frame (E : Type*) [DecidableEq E] : Matrix (Rows C E) (I ⊕ E) F :=
  fromBlocks (Matrix.of fun u i => if u.1 = i then cofactor (A u.1) u.2 else 0) 0 0 1

omit [DecidableEq I] [∀ i, DecidableEq (C i)] [DecidableEq E] in
theorem dimensions : Fintype.card (Rows C E) = Fintype.card (Sigma C) + Fintype.card (I ⊕ E) := by
  simp only [Rows,Fintype.card_sum,Fintype.card_sigma,Fintype.card_option,
    sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

omit [∀ i, DecidableEq (C i)] [DecidableEq E] [Fintype E] in
theorem blocks_apply (v : Sigma C → F) (i : I) (k : Option (C i)) :
    (blocks A E *ᵥ v) (inl ⟨i,k⟩) = (A i *ᵥ (fun j => v ⟨i,j⟩)) k := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blocks, of_apply, Sum.elim_inl]
  rw [sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro l _ ne
    exact sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ ne.symm,zero_mul]
  · simp

omit [∀ i, DecidableEq (C i)] [DecidableEq E] [Fintype E] in
theorem blocks_injective_iff :
    Function.Injective (blocks A E).mulVec ↔ ∀ i, Function.Injective (A i).mulVec := by
  constructor
  · intro inj i
    refine (zero_kernel _).mpr fun v hv => ?_
    let f : (l : I) → C l → F := Pi.single i v
    let y : Sigma C → F := fun j => f j.1 j.2
    have eq : blocks A E *ᵥ y = 0 := by
      funext u
      rcases u with ⟨l,k⟩|k
      · rw [blocks_apply]
        change (A l *ᵥ f l) k = 0
        by_cases h : l = i
        · subst l
          simp [f,hv]
        · simp [f,Pi.single_eq_of_ne h]
      · simp [mulVec,dotProduct,blocks]
    have z := (zero_kernel _).mp inj _ eq
    funext j
    have s := congrFun z ⟨i,j⟩
    simpa [y,f] using s
  · intro inj
    refine (zero_kernel _).mpr fun v hv => ?_
    funext j
    rcases j with ⟨i,k⟩
    have e : A i *ᵥ (fun j => v ⟨i,j⟩) = 0 := by
      funext l
      rw [← blocks_apply (E := E),hv]
      rfl
    exact congrFun ((zero_kernel _).mp (inj i) _ e) k

omit [Fintype I] [DecidableEq I] in
theorem dot_block (i : I) (j : C i) :
    ∑ x : Option (C i), cofactor (A i) x * A i x j = 0 :=
  cofactor_orth (A i) j

theorem orthogonal :
    (frame A E)ᵀ * blocks A E = 0 := by
  ext s t
  rcases t with ⟨j,c⟩
  rcases s with i | e
  · simp only [mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, transpose_apply, frame,
      blocks, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Sum.elim_inl,
      Sum.elim_inr,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero]
    rw [sum_eq_single j]
    · simp only [blockDiagonal'_apply_eq]
      by_cases q : j = i
      · subst i
        simpa using dot_block A j c
      · simp [q]
    · intro l _ ne
      exact sum_eq_zero fun k _ => by rw [blockDiagonal'_apply_ne _ _ _ ne,mul_zero]
    · simp
  · simp [mul_apply,frame,blocks,Fintype.sum_sum_type]

theorem frame_apply (v : I ⊕ E → F) (i : I) (k : Option (C i)) :
    (frame A E *ᵥ v) (inl ⟨i,k⟩) = cofactor (A i) k * v (inl i) := by
  simp [frame,mulVec,dotProduct,Fintype.sum_sum_type,ite_mul]

theorem frame_outside (v : I ⊕ E → F) (e : E) :
    (frame A E *ᵥ v) (inr e) = v (inr e) := by
  simp [frame,mulVec,dotProduct,Fintype.sum_sum_type,one_apply,ite_mul]

theorem frame_injective_iff :
    Function.Injective (frame A E).mulVec ↔ ∀ i, Function.Injective (A i).mulVec := by
  constructor
  · intro inj i
    apply (cofactor_ne_iff _).mp
    intro h
    have eq : frame A E *ᵥ Pi.single (inl i) 1 = 0 := by
      funext u
      rcases u with ⟨j,k⟩|e
      · rw [frame_apply]
        by_cases q : j = i
        · subst j
          simp [h]
        · simp [q]
      · simp [frame_outside]
    have z := congrFun ((zero_kernel _).mp inj _ eq) (inl i)
    simp at z
  · intro inj
    refine (zero_kernel _).mpr fun v hv => ?_
    funext j
    rcases j with i|e
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp ((cofactor_ne_iff (A i)).mpr (inj i))
      have q := congrFun hv (inl ⟨i,k⟩)
      rw [frame_apply] at q
      exact (mul_eq_zero.mp q).resolve_left hk
    · rw [← frame_outside A v e,hv]
      rfl

/-- One simultaneous contraction. It is immaterial whether any particular
square submatrix has a matching, or whether nonzero terms cancel. -/
theorem contract (X : Matrix (Rows C E) (Rows C E) F) :
    (fromBlocks X (blocks A E) (-(blocks A E)ᵀ) 0).det ≠ 0 ↔
      ((frame A E)ᵀ * X * frame A E).det ≠ 0 :=
  skew_border_nonsingular_iff _ _ _ dimensions (orthogonal A)
    ((blocks_injective_iff A).trans (frame_injective_iff A).symm)

end UMP.Shell.Border
