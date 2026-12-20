import UMP.HIShellActive

/-! # A single graded alternating table on arbitrary vector arguments

Restrict arbitrary probes to the required grade and side. Nothing here
screens the rectangular matrix used for a local cofactor.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
variable {I V F : Type} [Field F] [Fintype V] {r d : ℕ}

def argument (bud : I → V → F) (src : Fin r → V → F) :
    Coord I (V → F) r → V → F
  | inl i => bud i
  | inr (inl p) => p.2.2
  | inr (inr z) => src z

structure Ports (I V F : Type) (r d : ℕ) where
  start : I → ℕ
  tip : I → ℕ
  bud : I → V → F
  src : Fin r → V → F
  level : V → ℕ
  side : V → ℕ

namespace Ports
variable (p : Ports I V F r d) (X : Matrix V V F)

def allowed (u : Coord I (V → F) r) (i : V) : Prop :=
  p.level i = stage p.start d u ∧ p.side i = exterior p.tip u

instance (u : Coord I (V → F) r) (i : V) : Decidable (p.allowed u i) := by
  unfold allowed
  infer_instance

def vector (u : Coord I (V → F) r) (i : V) :=
  if p.allowed u i then argument p.bud p.src u i else 0

def form (v w : V → F) := ∑ i, ∑ j, v i * X i j * w j

def matrix : Table I (V → F) F r :=
  Matrix.of fun u v => form X (p.vector u) (p.vector v)

theorem pull {J : Type} (s : J → Coord I (V → F) r) (W : Matrix V J F)
    (agree : ∀ j, W.col j = argument p.bud p.src (s j))
    (support : ∀ j i, W i j ≠ 0 → p.allowed (s j) i) :
    (p.matrix X).submatrix s s = Wᵀ * X * W := by
  have ei (j : J) (i : V) : p.vector (s j) i = W i j := by
    rw [vector,← agree]
    split
    · rfl
    · symm; exact not_not.mp (fun ne => by have := support j i ne; contradiction)
  ext j k
  simp only [matrix,submatrix_apply,of_apply,form,ei,mul_apply,transpose_apply,sum_mul]
  rw [sum_comm]

theorem source {u v : Coord I (V → F) r} (h : p.matrix X u v ≠ 0) :
    ∃ i j, X i j ≠ 0 ∧ p.allowed u i ∧ p.allowed v j := by
  simp only [matrix,of_apply,form] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  refine ⟨i,j,right_ne_zero_of_mul (left_ne_zero_of_mul hj),?_,?_⟩
  · by_contra e
    simp [vector,e] at hj
  · by_contra e
    simp [vector,e] at hj

theorem grade (hg : Complementary d p.level X) :
    Complementary d (stage p.start d) (p.matrix X) := by
  intro u v nz
  obtain ⟨i,j,h,hu,hv⟩ := p.source X nz
  rw [← hu.1,← hv.1]
  exact hg _ _ h

theorem bipartite (hb : Complementary 1 p.side X) :
    Complementary 1 (exterior p.tip) (p.matrix X) := by
  intro u v nz
  obtain ⟨i,j,h,hu,hv⟩ := p.source X nz
  rw [← hu.2,← hv.2]
  exact hb _ _ h

/-- The row functional acts on every argument, even a vector that
does not come from a support. The side test alone gives the zero diagonal
in characteristic two. -/
theorem law (hb : Complementary 1 p.side X)
    (sk : ∀ i j, X i j = -X j i) : Law (p.matrix X) := by
  refine ⟨?_,?_,?_⟩
  · intro u v
    simp only [matrix,of_apply,form,← sum_neg_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [sk i j]
    ring
  · intro u
    by_contra h
    have := p.bipartite X hb u u h
    omega
  · let lin (a : I) (l : ℕ) (u : Coord I (V → F) r) : (V → F) →ₗ[F] F :=
      { toFun := fun z => p.matrix X (inr (inl (a,l,z))) u
        map_add' := by
          intro z w
          simp only [matrix,of_apply,form,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          simp only [vector,allowed,stage,staticAge,exterior,argument,Pi.add_apply]
          split_ifs <;> ring
        map_smul' := by
          intro c z
          simp only [matrix,of_apply,form,RingHom.id_apply,smul_eq_mul,mul_sum]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          simp only [vector,allowed,stage,staticAge,exterior,argument,Pi.smul_apply,smul_eq_mul]
          split_ifs <;> ring }
    exact ⟨lin,fun _ _ _ _ => rfl⟩

end Ports
end UMP.HI.Face.Stair.Layout
