import UMP.HIShellMenus

/-! # Signed one-crossing determinant data give the required local tests

The block port and exterior matrix are fixed during one replacement,
whereas the interior, the set of possible exits, even the ordering of the
interior may change. No choice of a nonvanishing replacement is assumed.
-/
namespace UMP.HI.Face.Stair
open Finset Matrix Shell.Contact
variable {n : ℕ} {I V F : Type} [DecidableEq I] [Field F] [AddCommGroup V] [Module F V]
    (g : Fin n → I) (x : I → Selection n → V)

/-- For a column port use the transposed local matrix. The exterior is
padded with the same identity slots as in the signed factorization. -/
def CutData (F : Type) [Field F] [Module F V] (D : ℕ) (ok : Selection n → Prop) : Prop :=
  ∀ Q, Q.card = D → ok Q → ∀ i, 0 < size g Q i →
    ∃ (b : ℕ) (p : Fin b) (B : Matrix (Fin b) (Fin b) F)
      (out : V →ₗ[F] (Fin b → F)),
    ∀ R : Selection n, R ⊆ block g i → R.card = size g Q i →
    ∃ (M : Matrix (Fin b) (Fin b) F) (A C X : Finset (Fin b))
      (σ : Equiv.Perm (Fin b)) (j : Fin b) (u : F),
      Exits M A C X ∧ X ⊆ A ∧ Through A C X σ j ∧ σ j = p ∧
      outside M A C σ = B ∧ u ≠ 0 ∧
      (∀ k, ∑ y, terminal (inside M A σ) p X y * entry M C y k =
        u * out (x i R) k) ∧
      (ok (patch g Q i R) ↔ M.det ≠ 0)

theorem tests_of_cuts {ok : Selection n → Prop} {D : ℕ}
    (data : CutData g x F D ok) : Tests g x F D ok := by
  intro Q num good i hi
  obtain ⟨b,p,B,out,raw⟩ := data Q num good i hi
  refine ⟨(rowDet B p).comp out,?_⟩
  intro R sub sz
  obtain ⟨M,A,C,X,σ,j,u,ex,inc,th,hp,outer,nz,valR,okR⟩ := raw R sub sz
  have eq : collapse M A C X σ p = B.updateRow p (u • out (x i R)) := by
    ext t k
    by_cases e : t = p
    · subst t
      rw [collapse_apply,updateRow_self,Pi.smul_apply,smul_eq_mul,valR]
    · simp [collapse,outer,e]
  rw [okR,collapse_det ex inc th,hp,eq,det_updateRow_smul,mul_ne_zero_iff,
    and_iff_right nz]
  rfl

end UMP.HI.Face.Stair
