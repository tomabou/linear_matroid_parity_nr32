import UMP.HIShellIndexForest

/-! # Drop trailing empty levels of the generated physical menus -/

namespace UMP.HI.Face.Stair.Layout
open Finset
variable {I W X F : Type} {n : ℕ} [Field F] {L : I → ℕ}
    (T : ∀ i, Fin (L i) → Forest W X F n)

def extent (i : I) :=
  (range (L i + 1)).sup (fun j => if (generate T i j).isEmpty then 0 else j)

theorem extent_le (i : I) : extent T i ≤ L i := by
  apply Finset.sup_le
  intro k m
  have := mem_range.mp m
  split <;> omega

def trim (i : I) (k : Fin (extent T i)) : Forest W X F n :=
  T i ⟨k.val,k.isLt.trans_le (extent_le T i)⟩

theorem extent_of_mem {i j} {R : Selection n} (m : R ∈ generate T i j) : j ≤ extent T i := by
  have hi : j ≤ L i := by
    unfold generate at m
    split at m
    · exact (show 0 < j ∧ j ≤ L i from by assumption).2
    · contradiction
  have no : (generate T i j).isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem m)
  have bot := Finset.le_sup (f := fun k => if (generate T i k).isEmpty then 0 else k)
    (mem_range.mpr (show j < L i + 1 from Nat.lt_succ_of_le hi))
  simp only [no,Bool.false_eq_true,↓reduceIte] at bot
  exact bot

theorem trim_eq : generate (trim T) = generate T := by
  funext i j
  by_cases h : j ≤ extent T i
  · have bound := h.trans (extent_le T i)
    by_cases pos : 0 < j
    · rw [generate,dite_eq_left ⟨pos,h⟩,generate,dite_eq_left ⟨pos,bound⟩]
      rfl
    · simp [generate,pos]
  · have none : generate T i j = [] := List.eq_nil_iff_forall_not_mem.mpr
      fun _ m => h (extent_of_mem T m)
    rw [none]
    simp [generate,h]

theorem trim_last (i : I) (pos : 0 < extent T i) :
    ∃ R, R ∈ generate (trim T) i (extent T i) := by
  rw [trim_eq]
  obtain ⟨k,_,e⟩ := Finset.exists_mem_eq_sup (range (L i+1))
    ⟨0,mem_range.mpr (by omega)⟩ (fun j => if (generate T i j).isEmpty then 0 else j)
  change extent T i = _ at e
  split at e
  · omega
  · rename_i ok
    rw [e]
    by_contra! empty
    exact ok (by rw [List.eq_nil_iff_forall_not_mem.mpr empty];rfl)

variable [DecidableEq I] [DecidableEq W]
    {g : Fin n → I} {x : I → Selection n → W → F}

theorem trim_built (a : Built T g x) : Built (trim T) g x :=
  fun i k => a i ⟨k.val,k.isLt.trans_le (extent_le T i)⟩

end UMP.HI.Face.Stair.Layout
