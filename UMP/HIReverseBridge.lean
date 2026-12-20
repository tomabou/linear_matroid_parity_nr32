import UMP.HIConstructBridge
import UMP.HIReverseInput
import UMP.HIReverse
import UMP.HIReverseStop

/-!
# Elimination from the same geometry used for the scan

No separate proof of the numerical preconditions is needed. The
first edge in the computed arm is the entry selected by the code.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment Model

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {P : State V F → Prop} {O : Set V}

theorem rules_of_invariant (a : c.Invariant P) (free : ∀ i b, c.reserve i b ∉ O) :
    Rules c P O := by
  apply rules_of_core a.core a.space free
  intro s k l i j x y st hk hl hi hj hx hy arc sep same f hf eq g hg
  obtain ⟨f',found,_,choice⟩ := (a.shape st hk hl hi hj hx hy arc sep same).found
  obtain rfl := Option.some.inj (found.symm.trans hf)
  obtain ⟨g',m⟩ := choice eq
  obtain rfl := Option.some.inj (m.first.symm.trans hg)
  exact ⟨m.splice.anchor,m.arc,m.out⟩

variable {n r N : ℕ} {A : PairMatrix F r n} {s : UMP.Selection n} {Z : Finset (Fin r)}

omit [DecidableEq F] in
theorem support_padded (h : Completed A s Z) :
    ∀ x y, Adj (padded h (N+1)) x y →
      x ∈ (setup s Z N).roots ∨ x ∈ (setup s Z N).input := by
  rintro (⟨i,b⟩|z|x) y e
  · exact Or.inr (mem_input i b)
  · cases y with
    | inl p =>
      have hz : z ∈ Z := by
        by_contra hn
        simp [Adj,padded,hn] at e
      simp [setup,hz]
    | inr j => cases j <;> simp [Adj,padded] at e
  · rcases y with ⟨j,b⟩|z|y <;> simp [Adj,padded] at e

end UMP.HI.Reverse
