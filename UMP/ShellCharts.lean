import UMP.ShellDeterminant

/-!
# Cofactor charts with a movable test row

Both before and after substitution, the vector is the image of an actual
signed cofactor column of a square matrix. The prefix contributes a row
slot in the right block. Contact with a new position fills that slot and
moves the terminal test to the left block.
-/
namespace UMP.Shell.Fold

open Matrix

variable {F V I N H : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
variable [Fintype H] [DecidableEq H]

def leftPart : ((I ⊕ N) → F) →ₗ[F] (I → F) where
  toFun f i := f (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightPart : ((I ⊕ N) → F) →ₗ[F] (N → F) where
  toFun f i := f (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Old exposure, with all signs fixed by determinant row replacement. -/
def before (B : Matrix I I F) (C : Matrix N N F) (P : Matrix N I F) (r : N)
    (e : (N → F) →ₗ[F] V) : V :=
  e (rightPart (Restore.slotCofactor (Matrix.fromBlocks B 0 P C) (.inr r)))

/-- New exposure with the test row on the left. -/
def after (X : Matrix H H F) (D : Matrix N N F) (Q : Matrix N H F) (s : H)
    (e : (H → F) →ₗ[F] V) : V :=
  e (leftPart (Restore.slotCofactor (Matrix.fromBlocks X 0 Q D) (.inl s)))

theorem before_probe (B : Matrix I I F) (C : Matrix N N F) (P : Matrix N I F) (r : N)
    (e : (N → F) →ₗ[F] V) (z : V →ₗ[F] F) :
    z (before B C P r e) =
    (Matrix.fromBlocks B 0 (P.updateRow r 0) (C.updateRow r (probe e z))).det := by
  rw [before]
  change z ((e.comp rightPart) _) = _
  rw [← det_probe]
  congr 1
  ext i j
  have ha (i : I) : rightPart (Pi.single (.inl i) 1 : (I ⊕ N) → F) = 0 := by
    ext k
    simp [rightPart]
  have hb (j : N) : rightPart (Pi.single (.inr j) 1 : (I ⊕ N) → F) = Pi.single j 1 := by
    ext k
    simp [rightPart,Pi.single_apply]
  cases i <;> cases j <;>
    simp [Matrix.updateRow_apply,probe,ha,hb]

theorem after_probe (X : Matrix H H F) (D : Matrix N N F) (Q : Matrix N H F) (s : H)
    (e : (H → F) →ₗ[F] V) (z : V →ₗ[F] F) :
    z (after X D Q s e) =
    (Matrix.fromBlocks (X.updateRow s (probe e z)) 0 Q D).det := by
  rw [after]
  change z ((e.comp leftPart) _) = _
  rw [← det_probe]
  congr 1
  ext i j
  have ha (i : H) : leftPart (Pi.single (.inl i) 1 : (H ⊕ N) → F) = Pi.single i 1 := by
    ext k
    simp [leftPart,Pi.single_apply]
  have hb (j : N) : leftPart (Pi.single (.inr j) 1 : (H ⊕ N) → F) = 0 := by
    ext k
    simp [leftPart]
  cases i <;> cases j <;>
    simp [Matrix.updateRow_apply,probe,ha,hb]

def decode : ((I ⊕ Unit) → F) →ₗ[F] F × (I → F) where
  toFun f := (f (.inr ()),fun i => f (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem bordered_update (B : Matrix I I F) (b : I → F) (e : F × (I → F) →ₗ[F] V)
    (z : V →ₗ[F] F) :
    (bordered B b e 0).updateRow (.inr ()) (probe (e.comp decode) z) =
      bordered B b e z := by
  have ha (i : I) : decode (Pi.single (.inl i) 1 : (I ⊕ Unit) → F) = (0,Pi.single i 1) := by
    apply Prod.ext
    · simp [decode,Pi.single_apply]
    · ext k
      simp [decode,Pi.single_apply]
  have hb : decode (Pi.single (.inr ()) 1 : (I ⊕ Unit) → F) = (1,0) := by
    apply Prod.ext
    · simp [decode]
    · ext k
      simp [decode]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.updateRow_apply,probe,ha,hb,bordered]

/-- The contact functional c is applied once to fill the old position in
C. Both the prefix and result can have arbitrary nonzero orientation. -/
def ChartChange (B : Matrix I I F) (X : Matrix H H F) (s : H)
    (out : (H → F) →ₗ[F] V) (c : V →ₗ[F] F) (v u : V) : Prop :=
  ∃ (n : ℕ) (C : Matrix (Fin n) (Fin n) F)
    (P : Matrix (Fin n) I F) (Q : Matrix (Fin n) H F)
    (r : Fin n) (e : (Fin n → F) →ₗ[F] V)
    (a b : F), a ≠ 0 ∧ b ≠ 0 ∧ v = a • before B C P r e ∧
      u = b • after X (C.updateRow r (probe e c)) Q s out

theorem ChartChange.toTransfer {B : Matrix I I F} {X : Matrix H H F}
    {s : H} {out : (H → F) →ₗ[F] V} {c : V →ₗ[F] F} {v u : V}
    (h : ChartChange B X s out c v u) :
    transfer B (fun z => X.updateRow s (probe out z)) c v u := by
  obtain ⟨n,C,P,Q,r,e,a,b,ha,hb,rfl,rfl⟩ := h
  refine ⟨n,fun z => C.updateRow r (probe e z),fun _ => P.updateRow r 0,
    fun _ => Q,⟨a,ha,?_⟩,b,hb,?_⟩
  · intro z
    rw [map_smul,smul_eq_mul,before_probe]
  · intro z
    rw [map_smul,smul_eq_mul,after_probe]

theorem ChartChange.direct {B : Matrix I I F} {b : I → F}
    {out : F × (I → F) →ₗ[F] V} {c : V →ₗ[F] F} {v u : V}
    (h : ChartChange B (bordered B b out 0) (.inr ()) (out.comp decode) c v u)
    (hb : B.det ≠ 0) : EndEquation B b out u (c v) := by
  have ht := h.toTransfer
  simp only [bordered_update] at ht
  exact ht.end_eq hb

/-- A current support with its free position in the complementary block. -/
def CurrentChart (B : Matrix I I F) (v : V) : Prop :=
  ∃ (n : ℕ) (C : Matrix (Fin n) (Fin n) F) (P : Matrix (Fin n) I F)
    (r : Fin n) (e : (Fin n → F) →ₗ[F] V) (a : F), v = a • before B C P r e

theorem CurrentChart.nonsingular {B : Matrix I I F} {v : V}
    (h : CurrentChart B v) (hv : v ≠ 0) : B.det ≠ 0 := by
  obtain ⟨n,C,P,r,e,a,rfl⟩ := h
  intro hb
  apply hv
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro z
  rw [map_smul,before_probe,det_fromBlocks_zero₁₂,hb,zero_mul,smul_zero]

/-- For an inherited exposure the outer support has a closed matrix L. -/
def ChartInherit (F : Type*) [Field F] [Module F V] (v u : V) : Prop :=
  ∃ (n m : ℕ) (C : Matrix (Fin n) (Fin n) F)
    (L : Matrix (Fin m) (Fin m) F) (P : Matrix (Fin n) (Fin m) F)
    (r : Fin n) (e : (Fin n → F) →ₗ[F] V)
    (a b : F), a ≠ 0 ∧ b ≠ 0 ∧ L.det ≠ 0 ∧ v = a • e (Restore.slotCofactor C r) ∧
      u = b • before L C P r e

theorem ChartInherit.toExterior {u v : V} (h : ChartInherit F v u) :
    exterior v u F := by
  obtain ⟨n,m,C,L,P,r,e,a,b,ha,hb,hl,rfl,rfl⟩ := h
  refine ⟨n,m,fun z => C.updateRow r (probe e z),L,fun _ => P.updateRow r 0,
    hl,⟨a,ha,?_⟩,b,hb,?_⟩
  · intro z
    rw [map_smul,smul_eq_mul,det_probe]
  · intro z
    rw [map_smul,smul_eq_mul,before_probe]

end UMP.Shell.Fold
