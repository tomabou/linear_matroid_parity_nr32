import UMP.ShellChainDefaults
import UMP.HIShellSurfaceTest
import UMP.RootStackBridge

/-!
# A common alternating table after eliminating the dormant vertices

A slot in U can be replaced by any of the exits of its owner. No
restriction is made on the contacts among slots. The remaining elements
of U can include mandatory auxiliary vertices. No minor of an individual
auxiliary pair has to be inverted.
-/
namespace UMP.HI.Face.Stair.Dormant
open Matrix Sum Shell.Chain

variable {I E U F : Type} {r a : ℕ} [Field F] [Fintype U] [DecidableEq U]

abbrev Outer (I E : Type) (r : ℕ) := Choice I E ⊕ Fin r
abbrev Raw (U I E F : Type) (r : ℕ) := Matrix (U ⊕ Outer I E r) (U ⊕ Outer I E r) F

def index (u : I → U) : Coord I E r → (U ⊕ Outer I E r) ⊕ U :=
  Sum.elim (inr ∘ u) (inl ∘ inr)

variable (u : I → U) (M : Raw U I E F r)
noncomputable def table : Table I E F r :=
  (Defaults.boundary M).submatrix (index u) (index u)

def grades (d : ℕ) (g : U ⊕ Outer I E r → ℕ) :=
  Sum.elim g (fun i : U => d - g (inl i))

theorem graded {d : ℕ} {g : U ⊕ Outer I E r → ℕ} (grade : Complementary d g M)
    (limit : ∀ i : U, g (inl i) ≤ d) (det : (M.submatrix inl inl).det ≠ 0) :
    Complementary d (grades d g ∘ index u) (table u M) := by
  have extg : Complementary d (grades d g) (Defaults.attach M) := by
    rintro (i|i) (j|j) h
    · exact grade i j h
    · cases i with
      | inl k =>
        by_cases e : j = k
        · subst j
          exact Nat.add_sub_of_le (limit k)
        · simp [Defaults.attach,e] at h
      | inr k => simp [Defaults.attach] at h
    · cases j with
      | inl k =>
        by_cases e : i = k
        · subst i
          exact Nat.sub_add_cancel (limit k)
        · simp [Defaults.attach,e] at h
      | inr k => simp [Defaults.attach] at h
    · simp [Defaults.attach] at h
  exact fun i j => extg.after (Defaults.base _) det (index u i) (index u j)

variable [AddCommGroup E] [Module F E]

/-- The same scalar linear combinations work on all exterior probes. -/
theorem law {g : U ⊕ Outer I E r → ℕ} (grade : Complementary (2*a+1) g M)
    (limit : ∀ i : U, g (inl i) ≤ 2*a+1) (det : (M.submatrix inl inl).det ≠ 0)
    (skew : ∀ i j, M i j = -M j i)
    (L : I → ℕ → (U ⊕ Outer I E r) → E →ₗ[F] F)
    (lin : ∀ i j v z, M (inr (inl (i,j,z))) v = L i j v z) :
    Law (table u M) := by
  have s : ∀ i j, Defaults.attach M i j = -Defaults.attach M j i := by
    rintro (i|i) (j|j)
    · exact skew i j
    all_goals simp [Defaults.attach]
  let R := Defaults.base (Outer I E r) (U := U)
  let D := Defaults.attach M
  have hD : (D.submatrix R R).det ≠ 0 := det
  let C := (D.submatrix R R)⁻¹ * D.submatrix R id
  let G (i : I) (j : ℕ) : (U ⊕ Outer I E r) ⊕ U → E →ₗ[F] F :=
    Sum.elim (L i j) (fun _ => 0)
  have extL (i : I) (j : ℕ) (v : (U ⊕ Outer I E r) ⊕ U) (z : E) :
      D (inl (inr (inl (i,j,z)))) v = G i j v z := by
    cases v with
    | inl k => exact lin i j k z
    | inr k => simp [G,D,Defaults.attach]
  refine ⟨fun i j => Root.UnitStep.Stack.skew_after s R hD _ _, ?_, ?_⟩
  · intro i
    by_contra ne
    have := graded u M grade limit det i i ne
    omega
  · refine ⟨fun i j v => G i j (index u v) -
        ∑ k : U, C k (index u v) • G i j (R k), ?_⟩
    intro i j v z
    change (D - D.submatrix id R * (D.submatrix R R)⁻¹ * D.submatrix R id)
      (inl (inr (inl (i,j,z)))) (index u v) = _
    rw [Matrix.mul_assoc]
    change (D - D.submatrix id R * C) _ _ = _
    simp [Matrix.mul_apply,extL,LinearMap.sum_apply,mul_comm]

end UMP.HI.Face.Stair.Dormant
