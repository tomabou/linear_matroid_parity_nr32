import UMP.Shell
import UMP.ShellBeta
import UMP.ShellLiveBound

/-! # Applying numerical directions to signed shell cofactors

Commitments are kept on the whole label set. Each local supply uses
only the part inside its own domain. Rows may be replaced or renumbered
between commitments. No relation on the identifiers is needed.
-/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

structure Offer (E X : Type) where
  inside : Finset E
  base : ℕ
  level : ℕ
  value : Finset E → X

variable {P Q : Finset E} {s t : Offer E X}

def Offer.admits (s : Offer E X) (P T : Finset E) :=
  P ∩ s.inside ⊆ T ∧ s.base + T.card = s.level

omit [AddCommGroup X] in
theorem Offer.mono (s : Offer E X) (pq : P ⊆ Q) (T : Finset E) (a : s.admits Q T) :
    s.admits P T := ⟨(Finset.inter_subset_inter_right pq).trans a.1,a.2⟩

/-- A test of every linear form agrees with a test over true supports. -/
def Exact (K : Type) [Field K] [Module K X] (s : Offer E X) (P : Finset E) (dir : R → X) :=
  ∀ z : X →ₗ[K] K, (∃ i, z (dir i) ≠ 0) ↔ ∃ T, s.admits P T ∧ z (s.value T) ≠ 0

theorem exact_span {dir : R → X} (sp : Submodule.span K (Set.range dir) =
    W K s.value s.base s.level (P ∩ s.inside)) : Exact K s P dir := by
  intro z
  simpa only [Offer.admits,and_assoc] using (Bridge.arrival_iff z dir sp).symm

theorem exact_path {ι : Type} [DecidableEq ι] {l : List ι} {x : ι → X} {D : ℕ}
    (cover : ∀ i, i ∈ l)
    (expand : ∀ T, s.admits P T → s.value T ≠ 0 → Expansion (F := K) x D s.base s.level (s.value T))
    {dir : R → X} (rows : Set.range dir =
      published x (W K s.value s.base s.level (P ∩ s.inside)) l) :
    Exact K s P dir := by
  apply exact_span
  rw [rows]
  apply span_published cover
  intro T sub ht
  by_cases zero : s.value T = 0
  · rw [zero]
    exact .zero
  · exact (expand T ⟨sub,ht⟩ zero).sparse

/-- A reference implementation for checking the identities with no basis data. -/
def Offer.full (s : Offer E X) (P T : Finset E) :=
  if P ∩ s.inside ⊆ T ∧ s.base + T.card = s.level then s.value T else 0

theorem full_exact (s : Offer E X) (P : Finset E) : Exact K s P (s.full P) := by
  intro z
  constructor
  · rintro ⟨T,h⟩
    unfold Offer.full at h
    split at h
    · next a => exact ⟨T,a,h⟩
    · exact (h (map_zero z)).elim
  · rintro ⟨T,a,h⟩
    exact ⟨T,by rw [Offer.full,ite_eq_left (show P ∩ s.inside ⊆ T ∧ s.base + T.card = s.level from a)]; exact h⟩

/-- Two actual supports, in the order required by a bilinear test. -/
def Coupled (s t : Offer E X) (P : Finset E) (A : X →ₗ[K] X →ₗ[K] K) :=
  ∃ Y Z, s.admits P Y ∧ t.admits P Z ∧ A (s.value Y) (t.value Z) ≠ 0

theorem coupled_iff {dir val : R → X} (a : Exact K s P dir) (b : Exact K t P val)
    (A : X →ₗ[K] X →ₗ[K] K) :
    (∃ i j, A (dir i) (val j) ≠ 0) ↔ Coupled s t P A := by
  constructor
  · rintro ⟨i,j,hij⟩
    obtain ⟨Y,hy,h⟩ := (a (A.flip (val j))).mp ⟨i,hij⟩
    obtain ⟨Z,hz,nz⟩ := (b (A (s.value Y))).mp ⟨j,h⟩
    exact ⟨Y,Z,hy,hz,nz⟩
  · rintro ⟨Y,Z,hy,hz,nz⟩
    obtain ⟨i,h⟩ := (a (A.flip (t.value Z))).mpr ⟨Y,hy,nz⟩
    obtain ⟨j,jh⟩ := (b (A (dir i))).mpr ⟨Z,hz,h⟩
    exact ⟨i,j,jh⟩

theorem Coupled.back {A : X →ₗ[K] X →ₗ[K] K}
    (h : Coupled s t Q A) (pq : P ⊆ Q) : Coupled s t P A := by
  obtain ⟨Y,Z,hy,hz,nz⟩ := h
  exact ⟨Y,Z,s.mono pq Y hy,t.mono pq Z hz,nz⟩

/-- The signed 2-by-2 minor as a bilinear form in the two exposure vectors. -/
def wedge (a b c d : X →ₗ[K] K) : X →ₗ[K] X →ₗ[K] K where
  toFun x := (a x) • d - (b x) • c
  map_add' x y := by
    rw [map_add,map_add,add_smul,add_smul]
    abel
  map_smul' k x := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,smul_sub,mul_smul]

theorem wedge_eq (a b c d : X →ₗ[K] K) (x y : X) :
    wedge a b c d x y = a x * d y - b x * c y := rfl

end UMP.Shell.Phase
