import UMP.HIShellDecode
import UMP.HIShellIndexForest

/-! # The generated forest menus determine unique physical addresses -/
namespace UMP.HI.Face.Stair.Layout

variable {I W X F : Type} {n : ℕ} [DecidableEq W] [Field F]
    [DecidableEq I] {g : Fin n → I} {L : I → ℕ} {x : I → Selection n → W → F}
    (T : ∀ i, Fin (L i) → Forest W X F n)

theorem generate_nodup (h : Built T g x) (i : I) (j : ℕ) :
    (generate T i j).Nodup := by
  cases j with
  | zero => simp [generate]
  | succ j =>
    by_cases lt : j < L i
    · apply List.nodup_iff_injective_get.mpr
      intro a b e
      exact (generate_independent T h i j lt).injective (congrArg (x i) e)
    simp [generate,lt]

theorem generate_entries_nodup (h : Built T g x) (i : I) (j : ℕ) :
    (entries (generate T i j)).Nodup :=
  entries_nodup (generate_nodup T h i j)

end UMP.HI.Face.Stair.Layout
