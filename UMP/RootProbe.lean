import UMP.RootDemand
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A rank proof for the fixed-probe test in §6.2

On a lifted support, weight the inverse option wires generically.
The low coordinates of the solution against a high probe are zero by
strict increase of the option ages. Thus the two ghost-to-ghost columns
of the Schur complement vanish on the ghost rows. If the whole system
is nonsingular its two ghost columns must be independent on source rows.
The argument does not require bipartite orientation of the probe.
-/

namespace UMP.Root
open Matrix

variable {O S K : Type*} [Field K]

/-- The inverse wire of a positive-cost option gives one nonzero pivot.
All other entries of that row are complementary contacts. -/
structure Rising (k : ℕ) (age : O → ℕ) (mate : O → O) (L : Matrix O O K) : Prop where
  gain : ∀ i, 2*k+1 < age (mate i) + age i
  unit : ∀ i, L (mate i) i ≠ 0
  tight : ∀ i j, j ≠ i → L (mate i) j ≠ 0 → age (mate i) + age j = 2*k+1

variable {k : ℕ} {age : O → ℕ} {mate : O → O} {L : Matrix O O K}

theorem Rising.lower (r : Rising k age mate L) (i j : O)
    (hne : j ≠ i) (entry : L (mate i) j ≠ 0) : age j < age i := by
  have := r.gain i
  have := r.tight i j hne entry
  omega

variable [Fintype O]

/-- Elimination by increasing level, with an arbitrary threshold.
No assumption that the levels are distinct is used. -/
theorem Rising.vanish (r : Rising k age mate L) (v : O → K) (p : O → Prop)
    (lower : ∀ i j, p i → age j < age i → p j)
    (rhs : ∀ i, p i → (L *ᵥ v) (mate i) = 0) :
    ∀ i, p i → v i = 0 := by
  classical
  have aux : ∀ n, ∀ i, age i = n → p i → v i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hn pi
      have hv := rhs i pi
      change (∑ j, L (mate i) j * v j) = 0 at hv
      rw [Finset.sum_eq_single i] at hv
      · exact (mul_eq_zero.mp hv).resolve_left (r.unit i)
      · intro j _ hji
        by_cases ht : L (mate i) j = 0
        · rw [ht,zero_mul]
        · have hlt := r.lower i j hji ht
          rw [ih (age j) (hlt.trans_eq hn) j rfl (lower i j pi hlt), mul_zero]
      · simp
  exact fun i => aux _ i rfl

theorem Rising.injective (r : Rising k age mate L) : Function.Injective L.mulVec := by
  intro u v heq
  have hz : L *ᵥ (u - v) = 0 := by rw [mulVec_sub, heq, sub_self]
  have h := r.vanish (u-v) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ => by rw [hz]; rfl)
  exact sub_eq_zero.mp (funext fun i => h i trivial)

theorem Rising.probe [DecidableEq O] (r : Rising k age mate L) (q : O → K)
    (hi : ∀ i, k < age i → q i = 0) :
    L *ᵥ (L⁻¹ *ᵥ q) = q ∧ ∀ i, age i ≤ k → (L⁻¹ *ᵥ q) i = 0 := by
  have hinv := Matrix.mulVec_injective_iff_isUnit.mp r.injective
  have solve : L *ᵥ (L⁻¹ *ᵥ q) = q := by
    rw [mulVec_mulVec, mul_nonsing_inv L ((isUnit_iff_isUnit_det _).mp hinv), one_mulVec]
  refine ⟨solve,r.vanish _ (fun i => age i ≤ k) (fun _ _ p h => h.le.trans p) ?_⟩
  intro i h
  rw [solve]
  apply hi
  have := r.gain i
  omega

/-- A ghost only meets low option endpoints. -/
structure HighProbes (k : ℕ) (age : O → ℕ)
    (Q : Matrix O (S ⊕ Bool) K) (T : Matrix (S ⊕ Bool) O K)
    (D : Matrix (S ⊕ Bool) (S ⊕ Bool) K) : Prop where
  input : ∀ b i, k < age i → Q i (.inr b) = 0
  output : ∀ b i, k < age i → T (.inr b) i = 0
  corner : ∀ b c, D (.inr b) (.inr c) = 0

variable [DecidableEq O]
variable (Q : Matrix O (S ⊕ Bool) K) (T : Matrix (S ⊕ Bool) O K)
variable (D : Matrix (S ⊕ Bool) (S ⊕ Bool) K)

/-- Column of the Schur complement restricted to source coordinates. -/
noncomputable def probeRay (L : Matrix O O K) (b : Bool) (s : S) : K :=
  D (.inl s) (.inr b) - (T *ᵥ (L⁻¹ *ᵥ Q.col (.inr b))) (.inl s)

theorem ghost_corner (rise : Rising k age mate L) (high : HighProbes k age Q T D)
    (b c : Bool) :
    D (.inr c) (.inr b) - (T *ᵥ (L⁻¹ *ᵥ Q.col (.inr b))) (.inr c) = 0 := by
  have hv := (rise.probe (Q.col (.inr b)) (high.input b)).2
  rw [high.corner, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : age i ≤ k
  · rw [hv i hi, mul_zero]
  · simp only [high.output c i (lt_of_not_ge hi), zero_mul]

variable [DecidableEq S]

noncomputable def probeTest (L : Matrix O O K) (b : Bool) : O ⊕ (S ⊕ Bool) → K :=
  Sum.elim (-(L⁻¹ *ᵥ Q.col (.inr b))) (Pi.single (Sum.inr b) 1)

variable [Fintype S]

theorem probeTest_eq (rise : Rising k age mate L) (high : HighProbes k age Q T D)
    (b : Bool) :
    fromBlocks L Q T D *ᵥ probeTest Q L b =
      Sum.elim (0 : O → K) (Sum.elim (probeRay Q T D L b) (0 : Bool → K)) := by
  rw [fromBlocks_mulVec]
  have sol := (rise.probe (Q.col (.inr b)) (high.input b)).1
  have left : probeTest Q L b ∘ Sum.inl = -(L⁻¹ *ᵥ Q.col (.inr b)) := rfl
  have right : probeTest Q L b ∘ Sum.inr = Pi.single (Sum.inr b) 1 := rfl
  rw [left, right, mulVec_single_one, mulVec_single_one, mulVec_neg, mulVec_neg,
    sol, neg_add_cancel, neg_add_eq_sub]
  funext i
  cases i with
  | inl i => rfl
  | inr p =>
    cases p with
    | inl i => rfl
    | inr c => exact ghost_corner Q T D rise high b c

/-- Projective independence follows from one nonsingular lifted support,
even if the two probes have different ages. -/
theorem independent_of_det (rise : Rising k age mate L)
    (high : HighProbes k age Q T D) (full : (fromBlocks L Q T D).det ≠ 0) :
    Independent (probeRay Q T D L false) (probeRay Q T D L true) := by
  have inj : Function.Injective (fromBlocks L Q T D).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr full))
  have nz : probeRay Q T D L false ≠ 0 := by
    intro hz
    have eq : probeTest Q L false = 0 := by
      apply inj
      rw [probeTest_eq Q T D rise high, hz, mulVec_zero]
      funext i
      rcases i with i | (i | b) <;> rfl
    have := congrFun eq (Sum.inr (Sum.inr false))
    simp [probeTest] at this
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change probeRay Q T D L false i ≠ 0 at hi
  by_contra h
  have proportional : probeRay Q T D L true i • probeTest Q L false =
      probeRay Q T D L false i • probeTest Q L true := by
    apply inj
    rw [mulVec_smul, mulVec_smul, probeTest_eq Q T D rise high,
        probeTest_eq Q T D rise high]
    funext a
    rcases a with a | (j | b)
    · simp
    · change probeRay Q T D L true i * probeRay Q T D L false j =
        probeRay Q T D L false i * probeRay Q T D L true j
      rw [mul_comm (probeRay Q T D L true i)]
      by_contra hn
      exact h ⟨j,i,hn⟩
    · simp
  have eq := congrFun proportional (Sum.inr (Sum.inr true))
  simp [probeTest] at eq
  exact hi eq.symm

/-- Algebraic specialization. The generic embedding and the specialization
may have different codomains. Setting the inverse wires to zero recovers
the lift itself. -/
theorem lifted_independent {B F : Type*} [CommRing B] [Field F]
    (gen : B →+* K) (ev : B →+* F) (embed : Function.Injective gen)
    (pencil : Matrix (O ⊕ S ⊕ Bool) (O ⊕ S ⊕ Bool) B)
    (generic : gen.mapMatrix pencil = fromBlocks L Q T D)
    (actual : (ev.mapMatrix pencil).det ≠ 0)
    (rise : Rising k age mate L) (high : HighProbes k age Q T D) :
    Independent (probeRay Q T D L false) (probeRay Q T D L true) := by
  apply independent_of_det Q T D rise high
  intro hz
  rw [← generic, ← RingHom.map_det, ← map_zero gen] at hz
  apply actual
  rw [← RingHom.map_det, embed hz, map_zero]

/-- Contrapositive suitable for transporting a failed fixed test. -/
theorem no_lift_of_failed_probe {B F : Type*} [CommRing B] [Field F]
    (gen : B →+* K) (ev : B →+* F) (embed : Function.Injective gen)
    (pencil : Matrix (O ⊕ S ⊕ Bool) (O ⊕ S ⊕ Bool) B)
    (generic : gen.mapMatrix pencil = fromBlocks L Q T D)
    (rise : Rising k age mate L) (high : HighProbes k age Q T D)
    (failed : UMP.Profile.Parallel (probeRay Q T D L false) (probeRay Q T D L true)) :
    (ev.mapMatrix pencil).det = 0 := by
  by_contra h
  exact (independent_iff _ _).mp
    (lifted_independent Q T D gen ev embed pencil generic h rise high) failed

end UMP.Root
