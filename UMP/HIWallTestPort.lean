import UMP.HIWallTestMask
import UMP.HIShellPort
import UMP.HIShellStagePassMenu

/-! # Replacement under a fixed successful wall probe

Both occurrences of a child column change simultaneously. The replacement
criterion is obtained from the current inverse, including after all earlier
replacements. All non-child columns (including the probe) are kept verbatim.
-/
namespace UMP.HI.Face.Stair.Wall
open Matrix Finset UMP.Shell.Border

variable {W J I E F : Type} [Field F] [Fintype W] [Fintype J]
    {X : Matrix W W F} {R B : Matrix W J F}

def pull (X : Matrix W W F) (R : Matrix W J F) : Matrix J J F := Rᵀ * X * R

theorem pull_alt (a : Alt X) (R : Matrix W J F) : Alt (pull X R) := by
  intro v
  rw [pull,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact a _

theorem alt_probe {T : Type} [Fintype T] (M : Matrix T T F) : Alt (Cuts.alt M) := by
  intro v
  simp only [Cuts.alt,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero,
    neg_mulVec,mulVec_transpose]
  change (∑ i, v i * _) = _
  rw [Fintype.sum_sum_type]
  change (v ∘ Sum.inl) ⬝ᵥ (M *ᵥ (v ∘ Sum.inr)) +
    (v ∘ Sum.inr) ⬝ᵥ (-((v ∘ Sum.inl) ᵥ* M)) = 0
  rw [dotProduct_mulVec,dotProduct_neg,dotProduct_comm,add_neg_cancel]

omit [Fintype J] in
theorem entry (X : Matrix W W F) (R : Matrix W J F) (i k : J) :
    pull X R i k = R.col i ⬝ᵥ (X *ᵥ R.col k) := by
  rw [pull,Matrix.mul_assoc,Matrix.mul_apply']
  rfl

variable [DecidableEq J]

theorem one_port (a : Alt X) (old : (pull X R).det ≠ 0) (p : J) :
    ∃ β : (W → F) →ₗ[F] F, ∀ B : Matrix W J F, (∀ i, i ≠ p → B.col i = R.col i) →
      ((pull X B).det ≠ 0 ↔ β (B.col p) ≠ 0) := by
  let M := pull X R
  let z := M⁻¹ *ᵥ Pi.single p 1
  have solve : M *ᵥ z = Pi.single p 1 := by
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr old),
      one_mulVec]
  have zp : z p = 0 := by
    have zero : z ⬝ᵥ (M *ᵥ z) = 0 := pull_alt a R z
    simpa only [solve,dotProduct_single_one] using zero
  let t := X *ᵥ (R *ᵥ z)
  refine ⟨(dotProductBilin F F).flip t,?_⟩
  intro B same
  have off (i k : J) (hi : i ≠ p) (hk : k ≠ p) : pull X B i k = pull X R i k := by
    rw [entry,entry,same i hi,same k hk]
  have unchanged : B *ᵥ z = R *ᵥ z := by
    funext w
    apply sum_congr rfl
    intro i _
    by_cases e : i = p
    · simp [e,zp]
    · exact congrArg (· * z i) (congrFun (same i e) w)
  rw [port p old (pull_alt a R) (pull_alt a B) off]
  change (pull X B *ᵥ z) p ≠ 0 ↔ B.col p ⬝ᵥ t ≠ 0
  rw [pull,← mulVec_mulVec,← mulVec_mulVec,unchanged]
  rfl

/-- Simultaneous existential replacement by induction on a prescribed
subset of ports. No rank or independence hypothesis on the generators. -/
theorem normalize (a : Alt X) (old : (pull X R).det ≠ 0)
    (S : J → Set (W → F)) (D : Finset J)
    (span : ∀ i ∈ D, R.col i ∈ Submodule.span F (S i)) :
    ∃ B : Matrix W J F, (pull X B).det ≠ 0 ∧
      (∀ i ∈ D, B.col i ∈ S i) ∧ ∀ i ∉ D, B.col i = R.col i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨R,old,by simp,by simp⟩
  | @insert p D fresh ih =>
    obtain ⟨C,nz,done,kept⟩ := ih (fun i m => span i (mem_insert_of_mem m))
    obtain ⟨β,criterion⟩ := one_port a nz p
    have hit : β (R.col p) ≠ 0 := by
      rw [← kept p fresh]
      exact (criterion C (fun _ _ => rfl)).mp nz
    obtain ⟨w,m,hw⟩ := Shell.span_iff_detect.mp (span p (mem_insert_self _ _)) β hit
    let B := C.updateCol p w
    have fix : B.col p = w := by ext; simp [B]
    have rest (i : J) (h : i ≠ p) : B.col i = C.col i := by ext; simp [B,h]
    refine ⟨B,(criterion B rest).mpr (by rwa [fix]),?_,?_⟩
    · intro i mi
      by_cases e : i = p
      · rwa [e,fix]
      · rw [rest i e]
        exact done i ((mem_insert.mp mi).resolve_left e)
    · intro i mi
      have e : i ≠ p := fun eq => mi (eq.symm ▸ mem_insert_self _ _)
      have n : i ∉ D := fun m => mi (mem_insert_of_mem m)
      exact (rest i e).trans (kept i n)

variable {n : ℕ} {Y : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {T : Matrix W (I ⊕ E) F} {x : I → Selection n → Y → F}
    {U P : I → Selection n} {records : I → List (Selection n)}

/-- A phase-specific linear embedding may include masks, reindexing or
both. The child supports in the conclusion all have their original lengths. -/
theorem stage_replace (a : Alt X) (old : (pull X T).det ≠ 0)
    (inside : ∀ i, P i ⊆ U i)
    (bases : ∀ i, Layout.StageBasis (x i) (U i) (P i).card (fun _ => True) (records i))
    (place : I → (Y → F) →ₗ[F] (W → F))
    (real : ∀ i, ∃ c : F, T.col (.inl i) = c • place i (x i (P i))) :
    ∃ (Q : I → Selection n) (B : Matrix W (I ⊕ E) F),
      (∀ i, Q i ∈ records i ∧ Q i ⊆ U i ∧ (Q i).card = (P i).card) ∧
      (∀ i, B.col (.inl i) = place i (x i (Q i))) ∧
      (∀ e, B.col (.inr e) = T.col (.inr e)) ∧ (pull X B).det ≠ 0 := by
  classical
  let S : I ⊕ E → Set (W → F) := Sum.elim
    (fun i => {z | ∃ R ∈ records i, z = place i (x i R)}) (fun _ => ∅)
  let D : Finset (I ⊕ E) := univ.image Sum.inl
  have span (j) (m : j ∈ D) : T.col j ∈ Submodule.span F (S j) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨c,eq⟩ := real i
    rw [eq]
    apply Submodule.smul_mem
    have inc : Submodule.span F {z | ∃ R ∈ records i, R ⊆ U i ∧
        R.card = (P i).card ∧ x i R = z} ≤
        (Submodule.span F (S (.inl i))).comap (place i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨R,mR,_,_,rfl⟩
      exact Submodule.subset_span ⟨R,mR,rfl⟩
    exact inc ((bases i).span (P i) (inside i) rfl trivial)
  obtain ⟨B,nz,changed,fixed⟩ := normalize a old S D span
  have data (i) : ∃ R ∈ records i, B.col (.inl i) = place i (x i R) :=
    changed (.inl i) (mem_image_of_mem _ (mem_univ i))
  choose Q mQ eq using data
  exact ⟨Q,B,fun i => ⟨mQ i,(bases i).genuine _ (mQ i)⟩,eq,
    fun e => fixed (.inr e) (by simp [D]),nz⟩

end UMP.HI.Face.Stair.Wall
