import UMP.ShellBorderLayout
import UMP.ShellChainMinor

/-!
# Contraction of oriented cuts in a single fixed minor

Keep all cuts when masking. Only the specified disjoint subfamily gets a
cofactor column. The complement retains one identity column per slot.
The equivalence includes failure of the cut balance at *any* depth.
-/
namespace UMP.Shell.Border.Cuts
open UMP.Shell.Contact Matrix Finset Sum

variable {V I T F : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] [Field F] {G : I → Gate V} {u v : T → V}
    {M : Matrix T T F}

def alt (A : Matrix T T F) : Matrix (T ⊕ T) (T ⊕ T) F :=
  fromBlocks 0 A (-Aᵀ) 0

theorem alt_det (A : Matrix T T F) : (alt A).det = A.det * A.det := by
  have eq : alt A = fromBlocks A 0 0 Aᵀ *
      fromBlocks (0 : Matrix T T F) 1 (-1) 0 := by
    rw [fromBlocks_multiply]
    simp [alt]
  rw [eq,det_mul,Shell.Chain.det_pair,det_fromBlocks_zero₁₂,mul_one,det_transpose]

omit [Fintype T] [DecidableEq T] in
theorem flip (M : Matrix T T F) (x y : T ⊕ T) :
    alt M x y = -alt M y x := by
  cases x <;> cases y <;> simp [alt]

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem inward (i : I) (respect : (G i).Respects u v M)
    (y : Small G u v i) (x : T ⊕ T) (nz : alt M x (small G u v i y) ≠ 0) :
    Sum.elim u v x ∈ (G i).H := by
  have m := small_in G u v i y
  cases e : (G i).b <;> cases x <;> simp [alt,small,e] at nz m ⊢
  · exact (show u y.val ∈ (G i).H → _ by simpa [Gate.direct,e] using respect _ _ nz) m
  · exact (show v y.val ∈ (G i).H → _ by simpa [Gate.direct,e] using respect _ _ nz) m

variable (G u v) (h : ∀ i, (G i).Balanced u v)

noncomputable def internal (M : Matrix T T F) (i : I) :
    Matrix (Option (Small G u v i)) (Small G u v i) F :=
  (alt M).submatrix (big G u v i ∘ expand h i) (small G u v i)

noncomputable def outer (M : Matrix T T F) :=
  (alt M).submatrix (left h) (left h)

noncomputable def condensed (M : Matrix T T F) :=
  let W := frame (internal G u v h M) (Ext G u v)
  Wᵀ * outer G u v h M * W

variable {G u v}
omit [Fintype I] [DecidableEq T] in
theorem arrange
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (respect : ∀ i, (G i).Respects u v M) :
    let p := Sum.elim (left h) (right (G := G) (u := u) (v := v))
    let Y := blocks (internal G u v h M) (Ext G u v)
    (alt M).submatrix p p = fromBlocks (outer G u v h M) Y (-Yᵀ) 0 := by
  intro p Y
  have up (x : Rows (Small G u v) (Ext G u v)) (y : Sigma (Small G u v)) :
      alt M (left h x) (right y) = Y x y := by
    rcases y with ⟨j,k⟩
    rcases x with ⟨i,z⟩|x
    · by_cases e : i = j
      · subst j
        simp only [Y,blocks,of_apply,Sum.elim_inl,blockDiagonal'_apply_eq]
        rfl
      · simp only [Y,blocks,of_apply,Sum.elim_inl,blockDiagonal'_apply_ne _ _ _ e]
        by_contra nz
        exact disjoint_left.mp (sep i j e)
          (big_in G u v i (expand h i z)) (inward j (respect j) k _ nz)
    · change _ = 0
      by_contra nz
      exact x.property j (inward j (respect j) k _ nz)
  ext x y
  rcases x with x|⟨i,k⟩ <;> rcases y with y|⟨j,l⟩
  · rfl
  · exact up x ⟨j,l⟩
  · exact (flip M _ _).trans (congrArg Neg.neg (up y ⟨i,k⟩))
  · change alt M (small G u v i k) (small G u v j l) = 0
    by_cases eq : i = j
    · subst j
      cases e : (G i).b <;> simp [small,alt,e]
    · by_contra nz
      exact disjoint_left.mp (sep i j eq)
        (small_in G u v i k) (inward j (respect j) l _ nz)

theorem arranged_iff
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (respect : ∀ i, (G i).Respects u v M) :
    M.det ≠ 0 ↔ (condensed G u v h M).det ≠ 0 := by
  let p := Equiv.ofBijective _ (split_bijective h sep)
  have r := det_submatrix_equiv_self p (alt M)
  change ((alt M).submatrix (Sum.elim (left h) right) (Sum.elim (left h) right)).det = _ at r
  rw [arrange h sep respect,alt_det] at r
  have e := contract (internal G u v h M) (outer G u v h M)
  rw [r] at e
  simpa [condensed] using e

theorem contract_iff {l : List (Gate V)} (G : I → Gate V) (mem : ∀ i, G i ∈ l)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (valid : ∀ g ∈ l, g.Valid u v M) :
    M.det ≠ 0 ↔ ∃ b : ∀ g ∈ l, g.Balanced u v,
      (condensed G u v (fun i => b _ (mem i)) (Gate.mask l u v M)).det ≠ 0 := by
  have dir (i) := Gate.mask_respects (u := u) (v := v) (M := M) (mem i)
  constructor
  · intro nz
    have b : ∀ g ∈ l, g.Balanced u v := fun g m =>
      of_not_not fun n => nz ((valid _ m).singular n)
    refine ⟨b,(arranged_iff _ sep dir).mp ?_⟩
    rwa [Gate.mask_det valid]
  · rintro ⟨b,ok⟩
    rw [← Gate.mask_det valid]
    exact (arranged_iff _ sep dir).mpr ok

end UMP.Shell.Border.Cuts
