import UMP.HIReducedFrameLayout

/-! # Transport of balance to the full slot set -/

namespace UMP.HI.PhaseLink.Reduced.Layout
open UMP.Shell.Contact Finset Sum

variable {T R V : Type} [Fintype T] [DecidableEq V] [Fintype R]
    (u : T → V) (v : R → V) (H : Finset V) (e : T ≃ R)

def dir : T ⊕ R → Bool := Sum.elim (fun _ => true) (fun _ => false)

def leftSlots :
    ↥(slots H u) ≃ {x : T ⊕ R // Sum.elim u v x ∈ H ∧ dir x = true} where
  toFun i := ⟨inl i.val,(mem_filter.mp i.property).2,rfl⟩
  invFun x := match x with
    | ⟨inl i,h⟩ => ⟨i,mem_filter.mpr ⟨mem_univ _,h.1⟩⟩
    | ⟨inr _,h⟩ => False.elim (Bool.noConfusion h.2)
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨(i|i),h⟩
    · rfl
    · exact False.elim (Bool.noConfusion h.2)

def rightSlots :
    ↥(slots H (v ∘ e)) ≃ {x : T ⊕ R // Sum.elim u v x ∈ H ∧ dir x = false} where
  toFun i := ⟨inr (e i.val),(mem_filter.mp i.property).2,rfl⟩
  invFun x := match x with
    | ⟨inl _,h⟩ => False.elim (Bool.noConfusion h.2)
    | ⟨inr i,h⟩ => ⟨e.symm i,mem_filter.mpr ⟨mem_univ _,by simpa using h.1⟩⟩
  left_inv := by
    intro i
    exact Subtype.ext (e.symm_apply_apply i.val)
  right_inv := by
    rintro ⟨(i|i),h⟩
    · exact False.elim (Bool.noConfusion h.2)
    · exact Subtype.ext (congrArg Sum.inr (e.apply_symm_apply i))

theorem counts (g : Gate V) (ok : g.Balanced u (v ∘ e)) :
    Fintype.card {x : T ⊕ R // Sum.elim u v x ∈ g.H ∧ dir x = g.b} =
      Fintype.card {x : T ⊕ R // Sum.elim u v x ∈ g.H ∧ dir x ≠ g.b} + 1 := by
  have hl := Fintype.card_congr (leftSlots u v g.H)
  have hr := Fintype.card_congr (rightSlots u v g.H e)
  rw [Fintype.card_coe] at hl hr
  cases b : g.b
  · simp only [Gate.Balanced,Gate.row,axis,b,Bool.false_eq_true,↓reduceIte] at ok
    simpa [hl,hr] using ok
  · simp only [Gate.Balanced,Gate.row,axis,b,↓reduceIte] at ok
    simpa [hl,hr] using ok

end UMP.HI.PhaseLink.Reduced.Layout
