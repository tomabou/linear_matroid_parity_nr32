import Mathlib.LinearAlgebra.Matrix.SchurComplement
import UMP.ShellRayTests

/-!
# A prefix with two exposed entrances

The prefix has one vacant row r. Fill it with the first contact, append
a second contact row and the external test column. The block determinant
is the signed difference of the two prefix probes. The arbitrary matrix
on the remaining interior can be singular. No row ordering is assumed.
-/
namespace UMP.Shell.Static
open Matrix Sum

variable {I J F : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

def fork (M : Matrix I I F) (r : I) (a b : I → F) (x y : F) :
    Matrix (I ⊕ Unit) (I ⊕ Unit) F :=
  fromBlocks (M.updateRow r a) (Matrix.of fun i _ => if i = r then x else 0)
    (Matrix.of fun _ => b) (Matrix.of fun _ _ => y)

theorem fork_det (M : Matrix I I F) (r : I) (a b : I → F) (x y : F) :
    (fork M r a b x y).det = (M.updateRow r a).det * y - (M.updateRow r b).det * x := by
  let s : Equiv.Perm (I ⊕ Unit) := Equiv.swap (inl r) (inr ())
  have sp : (fork M r a b x 0).submatrix s id = fork M r b a 0 x := by
    ext i j
    rcases i with i|_
    · by_cases e : i = r
      · subst i
        cases j <;> simp [s,fork]
      · have eq : s (inl i) = inl i := Equiv.swap_apply_of_ne_of_ne (by simp [e]) (by simp)
        cases j <;> simp [eq,fork,updateRow_apply,e]
    · cases j <;> simp [s,fork]
  have z (a b : I → F) (t : F) : (fork M r a b 0 t).det = (M.updateRow r a).det * t := by
    have e : (Matrix.of fun i : I => fun _ : Unit => if i = r then (0:F) else 0) = 0 := by
      ext
      simp
    rw [fork,e,det_fromBlocks_zero₁₂,det_unique (n := Unit)]; rfl
  have sx := congrArg Matrix.det sp
  unfold s at sx
  rw [det_permute,z,Equiv.Perm.sign_swap (by simp)] at sx
  change ((-1 : ℤ) : F) * _ = _ at sx
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at sx
  let W := fork M r a b 0 0
  let t (x y : F) : (I ⊕ Unit) → F := fun i => fork M r a b x y i (inr ())
  have col (x y : F) : W.updateCol (inr ()) (t x y) = fork M r a b x y := by
    ext i j
    cases i <;> cases j <;> simp [t,W,fork]
  have plus : t x y = t 0 y + t x 0 := by
    ext i
    cases i <;> simp [t,fork]
  rw [← col,plus,det_updateCol_add,col,col,z,neg_eq_iff_eq_neg.mp sx,sub_eq_add_neg]

theorem frame_det (M : Matrix I I F) (r : I) (a b : I → F) (x y : F)
    (P : Matrix J (I ⊕ Unit) F) (D : Matrix J J F) :
    (fromBlocks (fork M r a b x y) 0 P D).det =
      ((M.updateRow r a).det * y - (M.updateRow r b).det * x) * D.det := by
  rw [det_fromBlocks_zero₁₂,fork_det]


variable {V E : Type*} [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]

def turn (a b : V →ₗ[F] F) (x y : E) : V →ₗ[F] E :=
  a.smulRight y - b.smulRight x

/-- The cofactor coordinates of the two surviving terminal slots, possibly
projected away. `P` contains contacts in the allowed direction. -/
def project (J : Type*) (r : I) (x y : E) : (((I ⊕ Unit) ⊕ J) → F) →ₗ[F] E :=
  (LinearMap.proj (R := F) (φ := fun _ => F) (inl (inl r))).smulRight x +
    (LinearMap.proj (R := F) (φ := fun _ => F) (inl (inr ()))).smulRight y

def joined (M : Matrix I I F) (r : I) (e : (I → F) →ₗ[F] V) (a b : V →ₗ[F] F)
    (P : Matrix J (I ⊕ Unit) F) (D : Matrix J J F) :=
  fromBlocks (fork M r (Fold.probe e a) (Fold.probe e b) 0 0) 0 P D

def exposed (M : Matrix I I F) (r : I) (e : (I → F) →ₗ[F] V) (a b : V →ₗ[F] F)
    (x y : E) (P : Matrix J (I ⊕ Unit) F) (D : Matrix J J F) : E :=
  project J r x y (Restore.slotCofactor (joined M r e a b P D)ᵀ (inl (inr ())))

theorem exposed_eq (M : Matrix I I F) (r : I) (e : (I → F) →ₗ[F] V) (a b : V →ₗ[F] F)
    (x y : E) (P : Matrix J (I ⊕ Unit) F) (D : Matrix J J F) :
    exposed M r e a b x y P D = D.det • turn a b x y (e (Restore.slotCofactor M r)) := by
  apply Module.eval_apply_injective F
  apply LinearMap.ext
  intro z
  change z (project J r x y (Restore.slotCofactor _ _)) = z (_ • turn a b x y _)
  let P' := P.updateCol (inr ()) 0
  have eq :
      (((joined M r e a b P D)ᵀ.updateRow (inl (inr ()))
        (Fold.probe (project J r x y) z))ᵀ) =
      fromBlocks (fork M r (Fold.probe e a) (Fold.probe e b) (z x) (z y)) 0 P' D := by
    ext i j
    rcases j with (j|_)|_
    · rcases i with (i|_)|_ <;> simp [joined,fork,P']
    · rcases i with (i|_)|_
      · by_cases h : i = r
        · subst i
          simp [Fold.probe,project,fork]
        · simp [Fold.probe,project,fork,h,Ne.symm h]
      · simp [Fold.probe,project,fork]
      · simp [Fold.probe,project,P']
    · cases i <;> simp [joined]
  rw [← Fold.det_probe,← Matrix.det_transpose,eq,frame_det,Fold.det_probe,Fold.det_probe]
  simp only [map_smul,turn,LinearMap.sub_apply,LinearMap.smulRight_apply,map_sub,smul_eq_mul]
  exact mul_comm _ _

/-- External tests can be obtained from other row/column orderings. Only
their vanishing is needed, including when both projected slots vanish. -/
theorem direction (M : Matrix I I F) (r : I) (e : (I → F) →ₗ[F] V) (a b : V →ₗ[F] F)
    (x y : E) (P : Matrix J (I ⊕ Unit) F) (D : Matrix J J F)
    (hd : D.det ≠ 0) (v : E)
    (tests : ∀ z : E →ₗ[F] F, z v = 0 ↔ z (exposed M r e a b x y P D) = 0) :
    ∃ c : Fˣ, v = c • turn a b x y (e (Restore.slotCofactor M r)) := by
  apply ray_of_all_tests (F := F)
  intro z
  rw [tests,exposed_eq,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right hd]

end UMP.Shell.Static
