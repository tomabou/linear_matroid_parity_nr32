import UMP.HIShellDefaults

/-!
# Substitution on the exact endpoint type of the unit chains

U consists of a dormant vertex per group and an additional fixed block.
Increasing a height any number of times always removes exactly one
default and exposes exactly the final vector of the corresponding group.
-/
namespace UMP.HI.Face.Stair.Dormant
open Matrix Sum Shell.Chain
variable {I E F V : Type} {n r : ℕ} [DecidableEq I] [Fintype I]
    [Field F] [Fintype V] [DecidableEq V]

abbrev Live (h : I → ℕ) := {i // 0 < h i}
abbrev Still (h : I → ℕ) := {i // ¬0 < h i}
variable (h : I → ℕ) (D : Finset (Fin r))

def splitSlots : Live h ⊕ (Still h ⊕ V) ≃ I ⊕ V :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCompl (fun i => 0 < h i)).sumCongr (Equiv.refl _))

def port : Live h ⊕ Live h ⊕ ↥D → Ends h D
  | inl i => ⟨inl ⟨i.val,⟨0,i.property⟩⟩, by simp [Shell.Chain.keep,level]⟩
  | inr (inl i) => top D i.val i.property
  | inr (inr j) => ⟨inr (inr j),rfl⟩

theorem port_bijective : Function.Bijective (port h D) := by
  constructor
  · rintro (i|i|j) (k|k|l) q <;> simp [port,top] at q ⊢ <;> grind
  · rintro ⟨s|s|j,hp⟩
    · have a : s.2.val = 0 := by exact of_decide_eq_true hp
      have b : 0 < h s.1 := a ▸ s.2.isLt
      refine ⟨inl ⟨s.1,b⟩,Subtype.ext ?_⟩
      exact congrArg inl (Sigma.ext rfl (heq_of_eq (Fin.ext a.symm)))
    · have a := (last_iff h D s).mp hp
      have b : 0 < h s.1 := by omega
      refine ⟨inr (inl ⟨s.1,b⟩),Subtype.ext ?_⟩
      exact congrArg inr (congrArg inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by
        change h s.1 - 1 = s.2.val
        omega)))))
    · exact ⟨inr (inr j),rfl⟩

variable (x : I → Selection n → E) (g : Fin n → I) (Q : Selection n)

def expose : Live h ⊕ ↥D → Outer I E r
  | inl i => inl (i.val,h i.val-1,x i.val (part g Q i.val))
  | inr j => inr j.val

def substituted (M : Raw (I ⊕ V) I E F r) :=
  let f := Defaults.keep (splitSlots (V := V) h) (expose h D x g Q)
  M.submatrix f f

/-- Full signed identity at arbitrary heights and root sets, before any
validity or independence test. The scalar is the same for every support. -/
theorem det (M : Raw (I ⊕ V) I E F r) (ok : (M.submatrix inl inl).det ≠ 0) :
    (substituted h D x g Q M).det =
      (M.submatrix inl inl).det * (boundary (table inl M) x g h D Q).det := by
  let e := Equiv.ofBijective _ (port_bijective h D)
  have he : Defaults.query (splitSlots (V := V) h) (expose h D x g Q) =
      index (inl : I → I ⊕ V) ∘ site x g h D Q ∘ e := by
    funext i
    rcases i with i|i|i <;> rfl
  unfold substituted
  dsimp only
  rw [Defaults.substitute _ _ _ ok, he, ← submatrix_submatrix, ← submatrix_submatrix,
    det_submatrix_equiv_self]
  rfl

end UMP.HI.Face.Stair.Dormant
