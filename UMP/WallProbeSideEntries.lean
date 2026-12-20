import UMP.WallProbeSideTable

/-! # Entry formulas for the fixed two-sided table

The ordinary block is independent of the test functional and the
parent length. The test column applies the functional to the actual
masked vector, with no side restriction. The signs of the two test
entries are opposite, including in characteristic two.
-/

namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Border Finset Matrix Face.Stair

variable {V F : Type} [DecidableEq V] [Field F] (A : V → V → F)
    (mask : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)

def maskedVector (v : V ⊕ V → F) (x : V ⊕ V) : F :=
  if mask (Sum.elim id id x) then v x else 0

variable [Fintype V]

theorem masked_apply (v : V ⊕ V → F) :
    β (maskedVector mask v) =
      ∑ x, v x * (if mask (Sum.elim id id x) then β (Pi.single x 1) else 0) := by
  have expand : maskedVector mask v =
      ∑ x, maskedVector mask v x • Pi.single x (1 : F) := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  rw [expand,map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_smul,smul_eq_mul]
  simp [maskedVector]

theorem both_contact (v w : V ⊕ V → F) :
    pad V F v ⬝ᵥ (both A mask β *ᵥ pad V F w) =
      v ⬝ᵥ (Cuts.alt (Matrix.of A) *ᵥ w) := by
  simp [dotProduct,mulVec,Fintype.sum_option,pad,both]

theorem both_test_col (v : V ⊕ V → F) :
    pad V F v ⬝ᵥ (both A mask β *ᵥ Pi.single none 1) =
      β (maskedVector mask v) := by
  rw [masked_apply]
  simp [dotProduct,mulVec,Fintype.sum_option,pad,both,Pi.single_apply]

theorem both_test_row (v : V ⊕ V → F) :
    (Pi.single none 1) ⬝ᵥ (both A mask β *ᵥ pad V F v) =
      -β (maskedVector mask v) := by
  rw [masked_apply,single_dotProduct,one_mul]
  simp only [mulVec,dotProduct,Fintype.sum_option]
  change (0 : F) * 0 + ∑ x, -(if mask (Sum.elim id id x) then β (Pi.single x 1) else 0) * v x = _
  rw [zero_mul,zero_add,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [neg_mul,mul_comm]

theorem both_alt : Alt (both A mask β) := by
  have diag (x : Option (V ⊕ V)) : both A mask β x x = 0 := by
    rcases x with _|(_|_) <;> simp [both,Cuts.alt]
  have skew (x y : Option (V ⊕ V)) : both A mask β x y = -both A mask β y x := by
    cases x <;> cases y <;> simp [both]
    exact Cuts.flip _ _ _
  intro v
  simp only [dotProduct,mulVec,Finset.mul_sum]
  rw [← sum_product']
  refine sum_involution (fun ij _ => Prod.swap ij) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [skew i j]
    ring
  · rintro ⟨i,j⟩ _ nz e
    have s : j = i := congrArg Prod.fst e
    simp [s,diag] at nz

end UMP.HI.PhaseLink.Reduced.Named

namespace UMP.HI.PhaseLink.Reduced.Static

set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open UMP.Shell.Border Face.Stair

variable {F : Type} [Field F] {n r N : ℕ} (s : UMP.Selection n)
    (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) (prev : Cache n r N F) (ps : List (Frozen.Pivot (Node n r N)))
    (m : ℕ) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)

abbrev Body := ChildSlot s Z t j H prev ⊕ ↥(directSites s Z t j H)

def plug : Body s Z t j H prev → Site s Z t j H prev := Sum.map id some

def bodyVector : Body s Z t j H prev → Node n r N ⊕ Node n r N → F :=
  Sum.elim (cachedColumn s Z t j H prev)
    (fun z => Pi.single (Named.tag ((setup s Z N).base z.val) z.val) 1)

theorem commonPanel_body (i : Body s Z t j H prev) :
    (commonPanel s Z t j H prev).col (plug s Z t j H prev i) =
      Named.pad _ F (bodyVector s Z t j H prev i) := by
  funext x
  cases i with
  | inl i => rfl
  | inr z =>
    let y := Named.tag ((setup s Z N).base z.val) z.val
    change (if x = some y then (1 : F) else 0) = Named.pad _ F (Pi.single y 1) x
    cases x <;> simp [Named.pad,Pi.single_apply]

theorem commonPanel_probe :
    (commonPanel s Z t j H prev).col (.inr none) = Pi.single none 1 := by
  funext x
  simp [commonPanel,Pi.single_apply]

theorem commonTable_contact (i k : Body s Z t j H prev) :
    commonTable s Z t j H prev ps m β (plug s Z t j H prev i) (plug s Z t j H prev k) =
    bodyVector s Z t j H prev i ⬝ᵥ
      (Cuts.alt (Matrix.of (tightTable s Z t j ps)) *ᵥ bodyVector s Z t j H prev k) := by
  rw [commonTable,Wall.entry,commonPanel_body,commonPanel_body,Named.both_contact]

theorem commonTable_test_col (i : Body s Z t j H prev) :
    commonTable s Z t j H prev ps m β (plug s Z t j H prev i) (.inr none) =
      β (Named.maskedVector (stageMask s Z t j H m) (bodyVector s Z t j H prev i)) := by
  rw [commonTable,Wall.entry,commonPanel_body,commonPanel_probe,Named.both_test_col]

theorem commonTable_test_row (i : Body s Z t j H prev) :
    commonTable s Z t j H prev ps m β (.inr none) (plug s Z t j H prev i) =
      -β (Named.maskedVector (stageMask s Z t j H m) (bodyVector s Z t j H prev i)) := by
  rw [commonTable,Wall.entry,commonPanel_probe,commonPanel_body,Named.both_test_row]

theorem commonTable_alt : Alt (commonTable s Z t j H prev ps m β) :=
  Wall.pull_alt (Named.both_alt _ _ _) _

end UMP.HI.PhaseLink.Reduced.Static
