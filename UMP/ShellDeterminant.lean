import UMP.ShellOccupiedUpdate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Terminal probes by ordinary complementary determinants

Keep the probe as a symbolic linear functional. A single orientation scalar
must work for all probes on the same support. This prevents treating a
different sign per coordinate as a valid expansion.
-/
namespace UMP.Shell.Fold

open Matrix

variable {F V I N : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

/-- Signed scalar tests of a projected exposure. A permutation or a removed
forced edge may rescale all tests by the same nonzero factor. -/
def Represents (u : V) (T : (V →ₗ[F] F) → Matrix I I F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∀ z, z u = c * (T z).det

/-- Testing a raw terminal list gives a replacement row. -/
def probe (e : (I → F) →ₗ[F] V) (z : V →ₗ[F] F) : I → F :=
  fun i => z (e (Pi.single i 1))

theorem probe_dot (e : (I → F) →ₗ[F] V) (z : V →ₗ[F] F) (v : I → F) :
    v ⬝ᵥ probe e z = z (e v) := by
  have hv : ∑ i : I, v i • (Pi.single i 1 : I → F) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← hv, map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,probe]

theorem det_probe (B : Matrix I I F) (r : I)
    (e : (I → F) →ₗ[F] V) (z : V →ₗ[F] F) :
    (B.updateRow r (probe e z)).det = z (e (Restore.slotCofactor B r)) := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,
    ← probe_dot]
  change (fun i => B.adjugate i r) ⬝ᵥ probe e z = _
  simp only [adjugate_apply]
  rfl

/-- Appending the direct term creates a new column, and the test is the
entire bottom row of the bordered complementary block. -/
def bordered (B : Matrix I I F) (b : I → F) (e : F × (I → F) →ₗ[F] V)
    (z : V →ₗ[F] F) : Matrix (I ⊕ Unit) (I ⊕ Unit) F :=
  Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
    (Matrix.of (fun _ i => z (e (0,Pi.single i 1))))
    (Matrix.of (fun _ _ => z (e (1,0))))

theorem det_bordered (B : Matrix I I F) (hb : B.det ≠ 0) (b : I → F)
    (e : F × (I → F) →ₗ[F] V) (z : V →ₗ[F] F) :
    (bordered B b e z).det = z (e (Restore.endCofactor B b)) := by
  let : Invertible B := B.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hb)
  let q : (I → F) →ₗ[F] V := e.comp (LinearMap.inr F F (I → F))
  have he : (1, -(B⁻¹ *ᵥ b)) = ((1,0) : F × (I → F)) - (0,B⁻¹ *ᵥ b) := by
    simp
  rw [bordered,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (n := Unit),Matrix.sub_apply,
    Matrix.mul_assoc,Restore.endCofactor_eq B b hb,map_smul,map_smul,smul_eq_mul,
    he,map_sub,map_sub]
  congr 2
  change probe q z ⬝ᵥ (B⁻¹ *ᵥ b) = z (q (B⁻¹ *ᵥ b))
  rw [dotProduct_comm,probe_dot]

/-- Convert agreement of all scalar probe determinants to a signed vector.
No nonzero assumption on this vector or on a complementary minor. -/
theorem Represents.recover {u v : V} {T : (V →ₗ[F] F) → Matrix I I F}
    (rep : Represents u T) (eqn : ∀ z, (T z).det = z v) :
    ∃ d : F, d ≠ 0 ∧ u = d • v := by
  obtain ⟨d,hd,h⟩ := rep
  refine ⟨d,hd,Module.eval_apply_injective F ?_⟩
  apply LinearMap.ext
  intro z
  change z u = z (d • v)
  rw [h,eqn,map_smul,smul_eq_mul]

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Two genuine complementary blocks. The lower left block is arbitrary.
Only the forbidden contacts in the upper right block have to vanish. -/
def transfer (B : Matrix I I F) (X : (V →ₗ[F] F) → Matrix H H F)
    (c : V →ₗ[F] F) (v u : V) : Prop :=
  ∃ (n : ℕ) (C : (V →ₗ[F] F) → Matrix (Fin n) (Fin n) F)
    (P : (V →ₗ[F] F) → Matrix (Fin n) I F) (Q : (V →ₗ[F] F) → Matrix (Fin n) H F),
    Represents v (fun z => Matrix.fromBlocks B 0 (P z) (C z)) ∧
    Represents u (fun z => Matrix.fromBlocks (X z) 0 (Q z) (C c))

/-- This calculation cancels the occupied determinant only. In particular
C c may be singular, the prefix may be zero, and the two representations
need not use the same orientation. -/
theorem transfer.extract {B : Matrix I I F} {X : (V →ₗ[F] F) → Matrix H H F}
    {c : V →ₗ[F] F} {v u y : V} (tr : transfer B X c v u) (hb : B.det ≠ 0)
    (hx : ∀ z, (X z).det = z y) : ∃ d : F, d ≠ 0 ∧ u = (d*c v) • y := by
  obtain ⟨n,C,P,Q,⟨a,ha,hv⟩,⟨b,hb',hu⟩⟩ := tr
  refine ⟨b / (a * B.det),div_ne_zero hb' (mul_ne_zero ha hb),Module.eval_apply_injective F ?_⟩
  apply LinearMap.ext
  intro z
  change z u = z ((b / (a * B.det) * c v) • y)
  rw [hu,hv,det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂,hx,map_smul,smul_eq_mul,
    ← mul_assoc a,← mul_assoc (_ / _),div_mul_cancel₀ _ (mul_ne_zero ha hb)]
  ac_rfl

/-- The direct formula follows from the determinant of the enlarged block,
including the sign of the old target coordinates. -/
theorem transfer.end_eq {B : Matrix I I F} {b : I → F}
    {e : F × (I → F) →ₗ[F] V} {c : V →ₗ[F] F} {v u : V}
    (tr : transfer B (bordered B b e) c v u) (hb : B.det ≠ 0) :
    EndEquation B b e u (c v) := by
  obtain ⟨d,hd,he⟩ := tr.extract hb (det_bordered B hb b e)
  rw [Restore.endCofactor_eq B b hb,map_smul,smul_smul] at he
  have hmul : d * c v * B.det = d * B.det * c v := by ac_rfl
  rw [hmul,← map_smul,Prod.smul_mk,smul_eq_mul,mul_one] at he
  refine ⟨d * B.det,_,mul_ne_zero hd hb,he,?_⟩
  rw [mulVec_smul,mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),
    one_mulVec,smul_neg]

/-- Input to the moved-child rule. The entry z(e_i) is taken in the
original basis, before the determinant is evaluated. -/
theorem transfer.slot_eq {B : Matrix I I F} {r : I} {e : (I → F) →ₗ[F] V}
    {c : V →ₗ[F] F} {v u : V}
    (tr : transfer B (fun z => B.updateRow r (probe e z)) c v u) (hb : B.det ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ u = (d*c v) • e (Restore.slotCofactor B r) :=
  tr.extract hb (det_probe B r e)

/-- In the inheritance case the old exterior becomes a closed block.
No assumption that the child's own exposure is nonzero is required. -/
def exterior (v u : V) (F : Type*) [Field F] [Module F V] : Prop :=
  ∃ (n m : ℕ) (C : (V →ₗ[F] F) → Matrix (Fin n) (Fin n) F)
    (L : Matrix (Fin m) (Fin m) F) (P : (V →ₗ[F] F) → Matrix (Fin n) (Fin m) F),
    L.det ≠ 0 ∧ Represents v C ∧ Represents u (fun z => Matrix.fromBlocks L 0 (P z) (C z))

theorem exterior.extract {v u : V} (he : exterior v u F) :
    ∃ d : F, d ≠ 0 ∧ u = d • v := by
  obtain ⟨n,m,C,L,P,hl,⟨a,ha,hv⟩,⟨b,hb,hu⟩⟩ := he
  refine ⟨b * L.det / a,div_ne_zero (mul_ne_zero hb hl) ha,Module.eval_apply_injective F ?_⟩
  apply LinearMap.ext
  intro z
  change z u = z ((b * L.det / a) • v)
  rw [hu,det_fromBlocks_zero₁₂,map_smul,smul_eq_mul,hv,← mul_assoc (_ / _),
    div_mul_cancel₀ _ ha,mul_assoc]

end UMP.Shell.Fold
