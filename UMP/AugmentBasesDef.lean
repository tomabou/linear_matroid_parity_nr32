import UMP.AugmentSwap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Retained singleton labels in the original coordinates -/

namespace UMP.Augment
open Module
noncomputable section

variable {r n : ℕ} {F : Type} [Field F]

def augmentedColumns (A : PairMatrix F r n) (s : Selection n) (Z : Finset (Fin r)) :
    (↥s × Bool) ⊕ ↥Z → (Fin r → F) :=
  Sum.elim (columns A s) (fun i => Pi.single i.val 1)

def Completed (A : PairMatrix F r n) (s : Selection n) (Z : Finset (Fin r)) : Prop :=
  LinearIndependent F (augmentedColumns A s Z) ∧ 2 * s.card + Z.card = r

variable {s : Selection n} {A : PairMatrix F r n} {Z : Finset (Fin r)}

theorem Completed.independent (h : Completed A s Z) : Independent A s :=
  h.1.comp Sum.inl Sum.inl_injective

def Completed.basis (h : Completed A s Z) : Basis ((↥s × Bool) ⊕ ↥Z) F (Fin r → F) :=
  basisOfLinearIndependentOfCardEqFinrank' (augmentedColumns A s Z) h.1
    (by simpa [finrank_pi, Nat.mul_comm] using h.2)

@[simp] theorem Completed.basis_apply (h : Completed A s Z)
    (i : (↥s × Bool) ⊕ ↥Z) : h.basis i = augmentedColumns A s Z i := by
  unfold Completed.basis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end
end UMP.Augment
