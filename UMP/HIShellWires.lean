import UMP.HIShellDefaultEnds
import UMP.ShellRestingForced

/-! # Port permutation and projective invariance of simultaneous contraction -/
namespace UMP.HI.Face.Stair.Wires
open Shell.Border Matrix Sum Dormant Finset

variable {M R D F U V : Type} (h : M ⊕ R → ℕ)

abbrev Idle := {i : M // ¬ 0 < h (inl i)}
abbrev Free := {e : R // 0 < h (inr e)}
abbrev Outside (D : Type) := M ⊕ (Free h × Bool) ⊕ D
abbrev Opened (D : Type) := Dormant.Live h ⊕ Dormant.Live h ⊕ D

/-- The uncompressed slots include every maximal cut and every external
bud. A direct pair only occurs when chosen. -/
def connect : Marked (Idle h) (Opened h D) → M ⊕ Outside h D
  | inl i => inl i.val
  | inr (inl i) => inr (inl i.val)
  | inr (inr (inl ⟨inl i,_⟩)) => inr (inl i)
  | inr (inr (inl ⟨inr e,q⟩)) => inr (inr (inl (⟨e,q⟩,false)))
  | inr (inr (inr (inl ⟨inl i,_⟩))) => inl i
  | inr (inr (inr (inl ⟨inr e,q⟩))) => inr (inr (inl (⟨e,q⟩,true)))
  | inr (inr (inr (inr z))) => inr (inr (inr z))

def disconnect : M ⊕ Outside h D → Marked (Idle h) (Opened h D)
  | inl i => if q : 0 < h (inl i) then active (inr (inl ⟨inl i,q⟩)) else inl ⟨i,q⟩
  | inr (inl i) => if q : 0 < h (inl i) then active (inl ⟨inl i,q⟩) else bud ⟨i,q⟩
  | inr (inr (inl (e,false))) => active (inl ⟨inr e.val,e.property⟩)
  | inr (inr (inl (e,true))) => active (inr (inl ⟨inr e.val,e.property⟩))
  | inr (inr (inr z)) => active (inr (inr z))

def wire (D : Type) : Marked (Idle h) (Opened h D) ≃ M ⊕ Outside h D where
  toFun := connect h
  invFun := disconnect h
  left_inv := by
    rintro (⟨i,q⟩|⟨i,q⟩|⟨i|e,q⟩|⟨i|e,q⟩|z) <;> simp_all [connect,disconnect,active,bud]
  right_inv := by
    rintro (i|i|⟨e,false|true⟩|z) <;> simp only [disconnect] <;>
      first | rfl | split_ifs <;> rfl

variable [Field F] [Fintype V] [Fintype U] [DecidableEq U]

/-- Multiplying each column and corresponding row by the same unit
preserves singularity, even when the other columns vanish. -/
theorem transport {J : Type} [Fintype J] [DecidableEq J]
    (X : Matrix V V F) (P : Matrix V U F) (W : Matrix V J F)
    (e : J ≃ U) (cols : ∀ i, ∃ c : Fˣ, P.col (e i) = (c : F) • W.col i) :
    (Pᵀ * X * P).det ≠ 0 ↔ (Wᵀ * X * W).det ≠ 0 := by
  choose c hc using cols
  let D := diagonal fun i => (c i : F)
  have nz : D.det ≠ 0 := by simp [D,det_diagonal,prod_ne_zero_iff]
  have eq : P.submatrix id e = W * D := by
    ext v i
    rw [submatrix_apply,show P (id v) (e i) = (c i : F) * W v i from congrFun (hc i) v]
    simp [D,mul_comm]
  have rearr : (Pᵀ * X * P).submatrix e e =
      (P.submatrix id e)ᵀ * X * P.submatrix id e := by
    ext i j
    rfl
  rw [← det_submatrix_equiv_self e, rearr, eq, transpose_mul,
      Matrix.mul_assoc Dᵀ Wᵀ, ← Matrix.mul_assoc, Matrix.mul_assoc Dᵀ, det_mul,
      det_mul, det_transpose]
  simp [nz]

end UMP.HI.Face.Stair.Wires
