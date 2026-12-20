import UMP.HIShellSurfaceTest
import UMP.HIShellAppend

/-! # Incremental indexing and the actual Schur test on appended options -/
namespace UMP.HI.Face.Stair
open Finset Matrix Shell.Chain Sum
variable {I E F : Type} {n r : ℕ}
    {h l : I → ℕ} {Z W Y : Finset (Fin r)}

def gap (h l : I → ℕ) (i : I) := l i - h i

def fuse (inc : ∀ i, h i ≤ l i) : Slots h ⊕ Slots (gap h l) ≃ Slots l :=
  (Equiv.sigmaSumDistrib (fun i => Fin (h i)) (fun i => Fin (gap h l i))).symm.trans
    (Equiv.sigmaCongrRight fun i =>
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (inc i))))

def mask (old : W ⊆ Z) (sub : Y ⊆ W) : (↥(Z \ W) ⊕ ↥(W \ Y)) → ↥(Z \ Y)
  | inl d => ⟨d.val,mem_sdiff.mpr ⟨(mem_sdiff.mp d.property).1,
      fun c => (mem_sdiff.mp d.property).2 (sub c)⟩⟩
  | inr d => ⟨d.val,mem_sdiff.mpr ⟨old (mem_sdiff.mp d.property).1,
      (mem_sdiff.mp d.property).2⟩⟩

theorem mask_bij (old : W ⊆ Z) (sub : Y ⊆ W) : Function.Bijective (mask old sub) := by
  constructor
  · rintro (a|a) (b|b) eq
    · exact congrArg inl (Subtype.ext (congrArg (fun d : ↥(Z \ Y) => d.val) eq))
    · have e : a.val = b.val := congrArg Subtype.val eq
      exact ((mem_sdiff.mp a.property).2 (e.symm ▸ (mem_sdiff.mp b.property).1)).elim
    · have e : a.val = b.val := congrArg Subtype.val eq
      exact ((mem_sdiff.mp b.property).2 (e ▸ (mem_sdiff.mp a.property).1)).elim
    · exact congrArg inr (Subtype.ext (congrArg (fun d : ↥(Z \ Y) => d.val) eq))
  · intro c
    obtain ⟨cz,cy⟩ := mem_sdiff.mp c.property
    by_cases cw : c.val ∈ W
    · exact ⟨inr ⟨_,mem_sdiff.mpr ⟨cw,cy⟩⟩,rfl⟩
    · exact ⟨inl ⟨_,mem_sdiff.mpr ⟨cz,cw⟩⟩,rfl⟩

noncomputable def together (inc : ∀ i, h i ≤ l i) (old : W ⊆ Z) (sub : Y ⊆ W) :
    Shell.Chain.V (Slots h) (↥(Z \ W)) ⊕ Shell.Chain.V (Slots (gap h l)) (↥(W \ Y)) ≃
      Shell.Chain.V (Slots l) (↥(Z \ Y)) :=
  (combine _ _ _ _).trans ((fuse inc).sumCongr
    ((fuse inc).sumCongr (Equiv.ofBijective _ (mask_bij old sub))))

variable (x : I → Selection n → E)
def extra (h l : I → ℕ) (D : Finset (Fin r)) (v : Tape I n) :=
  choose (fun a : Slots (gap h l) =>
    (a.1, h a.1 + a.2.val, x a.1 (v a.1 (h a.1 + a.2.val + 1))))
    (Subtype.val : ↥D → Fin r)

theorem stacked {w v : Tape I n} (inc : ∀ i, h i ≤ l i) (old : W ⊆ Z) (sub : Y ⊆ W)
    (keep : ∀ i j, 0 < j → j ≤ h i → v i j = w i j) :
    Sum.elim (points x h (Z \ W) w) (extra x h l (W \ Y) v) =
      points x l (Z \ Y) v ∘ together inc old sub := by
  funext u
  rcases u with (a|(a|d))|(a|(a|d))
  · change inl (a.1,a.2.val,x a.1 (w a.1 (a.2.val+1))) =
      (inl (a.1,a.2.val,x a.1 (v a.1 (a.2.val+1))) :
        Shell.Chain.V (Choice I E) (Fin r))
    rw [keep _ _ (Nat.succ_pos _) a.2.isLt]
  · change inr (inl (a.1,a.2.val,x a.1 (w a.1 (a.2.val+1)))) =
      (inr (inl (a.1,a.2.val,x a.1 (v a.1 (a.2.val+1)))) :
        Shell.Chain.V (Choice I E) (Fin r))
    rw [keep _ _ (Nat.succ_pos _) a.2.isLt]
  · rfl
  · rfl
  · rfl
  · rfl

variable [DecidableEq I] [Fintype I] [Field F] (B : Table I E F r)

noncomputable def current (h : I → ℕ) (D : Finset (Fin r)) (w : Tape I n) :=
  residual (full B) (points x h D w)

/-- The only determinant on the left is on the new positions. -/
theorem test_extra {w v : Tape I n} (inc : ∀ i, h i ≤ l i) (old : W ⊆ Z) (sub : Y ⊆ W)
    (keep : ∀ i j, 0 < j → j ≤ h i → v i j = w i j)
    (nz : ((full B).submatrix (points x h (Z \ W) w) (points x h (Z \ W) w)).det ≠ 0) :
    let j := extra x h l (W \ Y) v
    let a := points x l (Z \ Y) v
    (((current x B h (Z \ W) w).submatrix j j).det ≠ 0 ↔
      ((full B).submatrix a a).det ≠ 0) ∧
    (((current x B h (Z \ W) w).submatrix j j).det ≠ 0 →
      residual (current x B h (Z \ W) w) j = current x B l (Z \ Y) v) := by
  intro j a
  have eq := stacked x inc old sub keep
  constructor
  · have d := det_union _ _ j nz
    unfold j at d
    rw [eq,← submatrix_submatrix,det_submatrix_equiv_self] at d
    change _ ↔ ((full B).submatrix (points x l (Z \ Y) v) (points x l (Z \ Y) v)).det ≠ 0
    rw [d,mul_ne_zero_iff,and_iff_right nz]
    rfl
  · exact residual_join _ _ _ _ _ eq nz

end UMP.HI.Face.Stair
