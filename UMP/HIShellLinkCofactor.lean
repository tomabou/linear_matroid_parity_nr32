import UMP.HIShellLinkFactor

/-! # The signed terminal vector and the complementary row

The same scalar orientation works for every test functional. In
particular, the contraction remains valid at a singular cut.
-/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def rowDet (M : Matrix I I F) (p : I) : (I → F) →ₗ[F] F where
  toFun z := (M.updateRow p z).det
  map_add' := det_updateRow_add M p
  map_smul' := det_updateRow_smul M p

def colDet (M : Matrix I I F) (p : I) : (I → F) →ₗ[F] F where
  toFun z := (M.updateCol p z).det
  map_add' := det_updateCol_add M p
  map_smul' := det_updateCol_smul M p

def coefficient (B : Matrix I I F) (p i : I) : F :=
  (B.updateCol p (Pi.single i 1)).det

def terminal (B : Matrix I I F) (p : I) (X : Finset I) : I → F :=
  ∑ i ∈ X, coefficient B p i • Pi.single i 1

def probe (B : Matrix I I F) (p : I) (X : Finset I) (z : (I → F) →ₗ[F] F) : Matrix I I F :=
  B.updateCol p (∑ i ∈ X, z (Pi.single i 1) • Pi.single i 1)

theorem represents (B : Matrix I I F) (p : I) (X : Finset I) :
    Fold.Represents (terminal B p X) (probe B p X) := by
  refine ⟨1,one_ne_zero,fun z => ?_⟩
  rw [one_mul,terminal,map_sum]
  change _ = colDet B p (∑ i ∈ X, z (Pi.single i 1) • Pi.single i 1)
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem terminal_apply (B : Matrix I I F) (p : I) (X : Finset I) (i : I) :
    terminal B p X i = if i ∈ X then coefficient B p i else 0 := by
  simp [terminal,Finset.sum_apply,Pi.single_apply]

def collapse (M : Matrix I I F) (R C X : Finset I) (σ : Equiv.Perm I) (p : I) : Matrix I I F :=
  (outside M R C σ).updateRow p (∑ i ∈ X, coefficient (inside M R σ) p i • entry M C i)

theorem collapse_det (h : Exits M R C X) (sub : X ⊆ R) {q : I}
    (a : Through R C X σ q) :
    M.det = (collapse M R C X σ (σ q)).det := by
  rw [h.partition]
  change _ = rowDet (outside M R C σ) (σ q)
    (∑ i ∈ X, coefficient (inside M R σ) (σ q) i • entry M C i)
  rw [map_sum]
  refine sum_congr rfl fun i m => ?_
  rw [factor a (sub m),Matrix.det_mul,map_smul,smul_eq_mul]
  rfl

theorem collapse_apply (M : Matrix I I F) (R C X : Finset I) (σ : Equiv.Perm I) (p j : I) :
    collapse M R C X σ p p j =
      ∑ i, terminal (inside M R σ) p X i * entry M C i j := by
  rw [collapse,updateRow_self,Finset.sum_apply]
  simp only [terminal_apply,ite_mul,zero_mul,Pi.smul_apply,smul_eq_mul]
  rw [← sum_filter]
  simp

end UMP.Shell.Contact
