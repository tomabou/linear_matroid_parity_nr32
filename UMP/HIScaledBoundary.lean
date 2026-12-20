import UMP.HIShellSurfaceRun

/-!
# Rescaling exits of the compressed alternating surface

Each group may use a different unit for every support. No assumption
about nonsingularity, matching terms or the size of the support is needed
for the determinant identity. This change of coordinates acts on the
compressed boundary only. Private edges of chains keep coefficient one.
-/
namespace UMP.HI.Face.Stair
open Matrix Sum Augment

variable {I E F : Type} {n r : ℕ} [Field F] [AddCommGroup E] [Module F E]

/-- The scalar can depend on the support; in particular the two families
have the same zero entries even on supports absent from a basis. -/
def Rescaled (F : Type) [Field F] [Module F E] (x y : Selection n → E) : Prop :=
  ∀ P, ∃ u : Fˣ, y P = (u : F) • x P

namespace Rescaled

variable {x y : Selection n → E} (h : Rescaled F x y)

noncomputable def coeff (P : Selection n) : Fˣ := Classical.choose (h P)

theorem spec (P : Selection n) : y P = (h.coeff P : F) • x P :=
  Classical.choose_spec (h P)

include h

theorem symm : Rescaled F y x := by
  intro P
  refine ⟨(h.coeff P)⁻¹,?_⟩
  rw [h.spec,smul_smul,Units.inv_mul,one_smul]

theorem ne_zero (P : Selection n) : y P ≠ 0 ↔ x P ≠ 0 := by
  rw [h.spec]
  simp [(h.coeff P).ne_zero]

theorem span_le {l : List (Selection n)} {U : Selection n} {j : ℕ} :
    Submodule.span F {z | ∃ R ∈ l, R ⊆ U ∧ R.card = j ∧ x R = z} ≤
    Submodule.span F {z | ∃ R ∈ l, R ⊆ U ∧ R.card = j ∧ y R = z} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨R,mem,sub,len,rfl⟩
  rw [h.symm.spec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨R,mem,sub,len,rfl⟩)

theorem independent {l : List (Selection n)}
    (basis : LinearIndependent F (fun i : Fin l.length => x (l.get i))) :
    LinearIndependent F (fun i : Fin l.length => y (l.get i)) := by
  have eq : (fun i : Fin l.length => y (l.get i)) =
      (fun i : Fin l.length => h.coeff (l.get i)) • (fun i => x (l.get i)) :=
    funext (fun i => h.spec (l.get i))
  rw [eq]
  exact basis.units_smul _

end Rescaled

variable [DecidableEq I] {x y : I → Selection n → E} {g : Fin n → I}
    {B : Table I E F r}

theorem Spans.rescale {m : Menu I n} (xs : Spans g m x F)
    (u : ∀ i, Rescaled F (x i) (y i)) : Spans g m y F := by
  intro i R sub pos
  rw [(u i).spec]
  exact Submodule.smul_mem _ _ ((u i).span_le (xs i R sub pos))

variable [Fintype I] (u : I → Selection n → Fˣ) (g : Fin n → I) (l : I → ℕ)
    (D : Finset (Fin r)) (P : Selection n)

/-- Only the last exit of each occupied block contributes a factor. -/
noncomputable def exitFactor (a : Ends l D) : Fˣ :=
  match a.val with
  | inr (inl j) => u j.1 (part g P j.1)
  | _ => 1

noncomputable def exitDiagonal : Matrix (Ends l D) (Ends l D) F :=
  diagonal fun a => (exitFactor u g l D P a : F)

variable (scale : ∀ i P, y i P = (u i P : F) • x i P)
include scale

theorem Law.exit_row (law : Law B) (a : Ends l D) (v : Coord I E r) :
    B (site y g l D P a) v =
      (exitFactor u g l D P a : F) * B (site x g l D P a) v := by
  rcases a with ⟨j|(j|d),_⟩
  · simp [site,exitFactor]
  · obtain ⟨L,rows⟩ := law.rows
    simp only [site,exitFactor,rows]
    rw [scale,map_smul,smul_eq_mul]
  · simp [site,exitFactor]


theorem Law.boundary_rescale (law : Law B) :
    boundary B y g l D P =
      exitDiagonal u g l D P * boundary B x g l D P * exitDiagonal u g l D P := by
  ext i j
  rw [exitDiagonal,mul_diagonal,diagonal_mul,boundary,boundary,
    submatrix_apply,submatrix_apply,law.exit_row u g l D P scale i,
    law.skew (site x g l D P i) (site y g l D P j),law.exit_row u g l D P scale j,
    law.skew (site x g l D P j) (site x g l D P i)]
  ring

omit scale in
theorem exitDiagonal_ne_zero : (exitDiagonal u g l D P).det ≠ 0 := by
  rw [exitDiagonal,det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => (exitFactor u g l D P a).ne_zero)

theorem Law.boundary_det_rescale (law : Law B) :
    (boundary B y g l D P).det =
      (exitDiagonal u g l D P).det ^ 2 * (boundary B x g l D P).det := by
  rw [law.boundary_rescale u g l D P scale,det_mul,det_mul]
  ring

omit scale
variable {g D}

theorem Reads.rescale {d : ℕ} {ok : Selection n → Prop}
    (data : Reads x g D B d ok) (law : Law B) (u : ∀ i, Rescaled F (x i) (y i)) :
    Reads y g D B d ok := by
  intro Q num h sz
  let c := fun i => (u i).coeff
  rw [data Q num h sz,law.boundary_det_rescale c g h D Q (fun i => (u i).spec)]
  exact ⟨mul_ne_zero (pow_ne_zero _ (exitDiagonal_ne_zero c g h D Q)),
    right_ne_zero_of_mul⟩

theorem Contracts.rescale {A : PairMatrix F r n} {s : Selection n}
    {Z : Finset (Fin r)} {b : Completed A s Z} {a : ℕ}
    (data : Contracts B g x b a) (law : Law B) (u : ∀ i, Rescaled F (x i) (y i)) :
    Contracts B g y b a :=
  fun j W inc len => (data j W inc len).rescale law u

end UMP.HI.Face.Stair
