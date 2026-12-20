import UMP.RootProbe
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Fixed-test obstruction on an actual selected principal block

A label has one variable for both endpoints. Homogenize each optional
column as X times its contact column plus (1-X) times its private mate wire.
At a Boolean specialization the chosen principal block is recovered with
only forced wires outside it. Generically all inverse weights are nonzero.
Thus a single nonsingular selected support suffices for probe independence,
without any hypothesis about interpolating at random field elements.
-/

namespace UMP.Root
open Matrix MvPolynomial

section Extension

variable {W F : Type*} [Field F] [DecidableEq W]

/-- Columns in the complement of the kept set meet only their mates. -/
def install (B : Matrix W W F) (keep : W → Prop) [DecidablePred keep]
    (mate : W → W) (wire : W → F) : Matrix W W F :=
  Matrix.of fun i j => if keep j then B i j else if i = mate j then wire j else 0

variable [Fintype W]

theorem install_det_ne (B : Matrix W W F) (keep : W → Prop) [DecidablePred keep]
    (mate : W → W) (wire : W → F) (inj : Function.Injective mate)
    (closed : ∀ i, keep (mate i) ↔ keep i) (unit : ∀ i, wire i ≠ 0)
    (actual : (B.submatrix (Subtype.val : Subtype keep → W) Subtype.val).det ≠ 0) :
    (install B keep mate wire).det ≠ 0 := by
  let M := install B keep mate wire
  let C₀ := B.submatrix (Subtype.val : Subtype keep → W) (Subtype.val : Subtype keep → W)
  have core : Function.Injective C₀.mulVec := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr actual))
  have hz (v : W → F) (eq : M *ᵥ v = 0) : v = 0 := by
    have sub : C₀ *ᵥ (v ∘ Subtype.val) = 0 := by
      funext i
      have hi := congrFun eq i.val
      change ∑ j, M i.val j * v j = 0 at hi
      rw [← Fintype.sum_subtype_add_sum_subtype keep] at hi
      have off : ∑ j : {j // ¬keep j}, M i.val j.val * v j.val = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hn : i.val ≠ mate j.val := by
          intro h
          exact j.property ((closed _).mp (h ▸ i.property))
        simp [M, install, j.property, hn]
      rw [off,add_zero] at hi
      change (∑ j : Subtype keep, B i.val j.val * v j.val) = 0
      exact (Finset.sum_congr rfl (fun j _ => by simp [M,install,j.property])).trans hi
    have zero : v ∘ (Subtype.val : Subtype keep → W) = 0 := by
      apply core
      rw [sub,mulVec_zero]
    funext i
    by_cases hi : keep i
    · exact congrFun zero ⟨i,hi⟩
    · have h := congrFun eq (mate i)
      change (∑ j, M (mate i) j * v j) = 0 at h
      rw [Finset.sum_eq_single i] at h
      · have hdiag : M (mate i) i = wire i := by simp [M,install,hi]
        rw [hdiag] at h
        exact (mul_eq_zero.mp h).resolve_left (unit i)
      · intro j _ hji
        by_cases hj : keep j
        · exact mul_eq_zero.mpr (.inr (congrFun zero ⟨j,hj⟩))
        · simp [M,install,hj,inj.ne hji.symm]
      · simp
  have hinj : Function.Injective M.mulVec := by
    intro u v h
    apply sub_eq_zero.mp
    apply hz
    rw [mulVec_sub,h,sub_self]
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp hinj))

end Extension

section Pencil
variable {O S G F : Type*} [Field F] [DecidableEq O] [DecidableEq S]

abbrev Slot (O S : Type*) := O ⊕ (S ⊕ Bool)

def fullMate (mate : O → O) : Slot O S → Slot O S := Sum.map mate id

def fullWire (wire : O → F) : Slot O S → F := Sum.elim wire (fun _ => 1)

abbrev kept (label : O → G) (choose : G → Bool) (i : Slot O S) : Prop :=
  Sum.elim (choose ∘ label) (fun _ => true) i = true

variable (B : Matrix (Slot O S) (Slot O S) F)
variable (label : O → G) (mate : O → O) (wire : O → F)

noncomputable def weight (i : Slot O S) : MvPolynomial G F :=
  Sum.elim (fun e => X (label e)) (fun _ => 1) i

noncomputable def pencil : Matrix (Slot O S) (Slot O S) (MvPolynomial G F) :=
  Matrix.of fun i j =>
    weight label j * C (B i j) +
      (1 - weight label j) * C (if i = fullMate mate j then fullWire wire j else 0)

variable [Fintype O] [Fintype S]
/-- At a Boolean setting, the unselected options become private wires. -/
theorem pencil_at (choose : G → Bool) :
    (eval (fun g => if choose g then (1 : F) else 0)).mapMatrix (pencil B label mate wire)
      = install B (kept label choose) (fullMate mate) (fullWire wire) := by
  ext i j
  change (eval (fun g => if choose g then (1 : F) else 0))
    (pencil B label mate wire i j) = _
  cases j with
  | inl e =>
    cases h : choose (label e) <;>
      simp [pencil,weight,install,kept,Function.comp_def,h]
  | inr s => simp [pencil,weight,install,kept]


theorem pencil_at_nonsingular (choose : G → Bool)
    (hinv : Function.Involutive mate) (sym : ∀ i, label (mate i) = label i)
    (nz : ∀ i, wire i ≠ 0)
    (actual : (B.submatrix (Subtype.val : Subtype (kept label choose) → Slot O S)
       Subtype.val).det ≠ 0) :
    ((eval (fun g => if choose g then (1 : F) else 0)).mapMatrix
      (pencil B label mate wire)).det ≠ 0 := by
  rw [pencil_at]
  apply install_det_ne _ _ _ _ _ _ _ actual
  · have h : Function.Involutive (fullMate (S := S) mate) := by
      intro i
      cases i <;> simp [fullMate,hinv _]
    exact h.injective
  · intro i
    cases i <;> simp [kept,fullMate,sym]
  · intro i
    cases i <;> simp [fullWire,nz]

abbrev RationalWeights (G F : Type*) [Field F] := FractionRing (MvPolynomial G F)

noncomputable def asGeneric (G F : Type*) [Field F] :
    MvPolynomial G F →+* RationalWeights G F :=
  algebraMap (MvPolynomial G F) (RationalWeights G F)

omit [DecidableEq O] [DecidableEq S] [Fintype O] [Fintype S] in
theorem generic_injective (G F : Type*) [Field F] :
    Function.Injective (asGeneric G F) :=
  IsFractionRing.injective _ _

noncomputable def weighted : Matrix (Slot O S) (Slot O S) (RationalWeights G F) :=
  (asGeneric G F).mapMatrix (pencil B label mate wire)

theorem weighted_rising {k : ℕ} (age : O → ℕ)
    (hinv : Function.Involutive mate) (nz : ∀ i, wire i ≠ 0)
    (gain : ∀ i, 2*k+1 < age (mate i) + age i)
    (tight : ∀ i j, B (.inl i) (.inl j) ≠ 0 → age i + age j = 2*k+1) :
    Rising k age mate (weighted B label mate wire).toBlocks₁₁ := by
  refine ⟨gain, ?_, ?_⟩
  · intro i
    change asGeneric G F (pencil B label mate wire (.inl (mate i)) (.inl i)) ≠ 0
    intro h
    rw [← map_zero (asGeneric G F)] at h
    have href := congrArg (eval (fun _ : G => (0 : F))) (generic_injective G F h)
    simp [pencil,weight,fullMate,fullWire,nz] at href
  · intro i j hji hn
    apply tight
    intro hz
    apply hn
    change asGeneric G F (pencil B label mate wire (.inl (mate i)) (.inl j)) = 0
    simp [pencil,weight,fullMate,hz,hinv.injective.ne hji.symm]

theorem weighted_high {k : ℕ} (age : O → ℕ)
    (high : HighProbes k age B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) :
    HighProbes k age (weighted B label mate wire).toBlocks₁₂
      (weighted B label mate wire).toBlocks₂₁ (weighted B label mate wire).toBlocks₂₂ := by
  constructor
  · intro b i hi
    have hz : B (.inl i) (.inr (.inr b)) = 0 := high.input b i hi
    change asGeneric G F (pencil B label mate wire (.inl i) (.inr (.inr b))) = 0
    simp [pencil,weight,hz]
  · intro b i hi
    have hz : B (.inr (.inr b)) (.inl i) = 0 := high.output b i hi
    change asGeneric G F (pencil B label mate wire (.inr (.inr b)) (.inl i)) = 0
    simp [pencil,weight,fullMate,hz]
  · intro b t
    have hz : B (.inr (.inr b)) (.inr (.inr t)) = 0 := high.corner b t
    change asGeneric G F (pencil B label mate wire (.inr (.inr b)) (.inr (.inr t))) = 0
    simp [pencil,weight,hz]

noncomputable def genericProbe : Bool → S → RationalWeights G F :=
  let M := weighted B label mate wire
  probeRay M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ M.toBlocks₁₁

/-- The formal responses of two fixed probes are independent whenever
a Boolean choice of whole labels gives a nonsingular principal support.
There is no field-size restriction and no bipartiteness hypothesis. -/
theorem selected_independent {k : ℕ} (age : O → ℕ) (choose : G → Bool)
    (hinv : Function.Involutive mate) (sym : ∀ i, label (mate i) = label i)
    (nz : ∀ i, wire i ≠ 0)
    (gain : ∀ i, 2*k+1 < age (mate i) + age i)
    (tight : ∀ i j, B (.inl i) (.inl j) ≠ 0 → age i + age j = 2*k+1)
    (high : HighProbes k age B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂)
    (actual : (B.submatrix (Subtype.val : Subtype (kept label choose) → Slot O S)
       Subtype.val).det ≠ 0) :
    Independent (genericProbe B label mate wire false) (genericProbe B label mate wire true) := by
  have rise := weighted_rising B label mate wire age hinv nz gain tight
  have probe := weighted_high B label mate wire age high
  have spec := pencil_at_nonsingular B label mate wire choose hinv sym nz actual
  exact lifted_independent _ _ _ (asGeneric G F) _ (generic_injective G F) _
    (fromBlocks_toBlocks (weighted B label mate wire)).symm spec rise probe

end Pencil
end UMP.Root
