import UMP.ShellVisible

/-! # Project the cofactor family only after kernel contraction -/
namespace UMP.Shell.Border
open Matrix Sum
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {E : Type*} [Fintype E] [DecidableEq E]
    (A : ∀ i, Matrix (Option (C i)) (C i) F)
    (keep : ∀ i, Option (C i) → Bool)

def permit (E : Type*) : Rows C E → Bool :=
  Sum.elim (fun z => keep z.1 z.2) (fun _ => true)

noncomputable def display (E : Type*) [DecidableEq E] : Matrix (Rows C E) (I ⊕ E) F :=
  fromBlocks (Matrix.of fun z i => if z.1 = i then visible (A z.1) (keep z.1) z.2 else 0) 0 0 1

omit [Fintype I] [Fintype E] in
theorem expose_frame :
    exposed (permit keep E) (frame A E) = display A keep E := by
  ext u v
  rcases u with ⟨i,j⟩|e <;> rcases v with k|l <;>
    simp [exposed,project,permit,frame,display,visible] <;> split_ifs <;> simp_all

noncomputable def surface (X : Matrix (Rows C E) (Rows C E) F) :=
  (display A keep E)ᵀ * X * display A keep E

theorem projected_contract (X : Matrix (Rows C E) (Rows C E) F)
    (mask : Screened (permit keep E) X) :
    (fromBlocks X (blocks A E) (-(blocks A E)ᵀ) 0).det ≠ 0 ↔
      (surface A keep X).det ≠ 0 := by
  rw [contract,external_projection mask,expose_frame]
  rfl

variable {X : Matrix (Rows C E) (Rows C E) F}

omit [Fintype I] [Fintype E] in
theorem outside_display (e : E) (u : Rows C E) :
    display A keep E u (inr e) = if u = inr e then 1 else 0 := by
  cases u <;> simp [display,one_apply]

omit [Fintype I] [Fintype E] in
theorem resting_display (i : I) (t : Option (C i))
    (single : ∀ j, j ≠ t → visible (A i) (keep i) j = 0) (u : Rows C E) :
    display A keep E u (inl i) =
      if u = inl ⟨i,t⟩ then visible (A i) (keep i) t else 0 := by
  rcases u with ⟨l,j⟩ | e
  · by_cases h : l = i
    · subst l
      by_cases eq : j = t
      · subst j
        simp [display]
      · simp [display,single j eq,eq]
    · simp [display,h]
  · simp [display]

/-- Only the outside block is screened. A confined terminal row survives
as a single forced contact, even when its cofactor is zero. -/
theorem resting_row (i : I) (t : Option (C i)) (b : E)
    (single : ∀ j, j ≠ t → visible (A i) (keep i) j = 0)
    (tip : ∀ z, X (inl ⟨i,t⟩) z ≠ 0 → z = inr b) (v : I ⊕ E) :
    surface A keep X (inl i) v =
      if v = inr b then visible (A i) (keep i) t * X (inl ⟨i,t⟩) (inr b) else 0 := by
  let u : Rows C E := inl ⟨i,t⟩
  have left (z : Rows C E) :
      ((display A keep E)ᵀ * X) (inl i) z = visible (A i) (keep i) t * X u z := by
    simp [mul_apply,resting_display A keep i t single,u]
  rw [surface,Matrix.mul_apply]
  simp only [left]
  rw [Finset.sum_eq_single (inr b)]
  · cases v <;> simp [display,one_apply,u,eq_comm]
  · intro z _ ne
    rw [show X u z = 0 from not_not.mp (fun h => ne (tip z h)),mul_zero,zero_mul]
  · simp

end UMP.Shell.Border
