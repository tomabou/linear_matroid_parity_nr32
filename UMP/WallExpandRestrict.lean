import UMP.WallJoinMatrix
import UMP.ShellChainMinorAppend

/-! # Restricting one physical table to an arbitrary list of records

Both endpoints of each retained record, the start and the probe are read
from a single matrix. No distinctness hypothesis on the list, no shape
test and no successful probe are required.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ}
    (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N)))
    {xs ys : List (Records.Pair n r N F)}
    (k : ℕ) (β : Test n r N F) (q : Fin xs.length → Fin ys.length)

theorem restrict_test (get : ∀ i, ys.get (q i) = xs.get i) :
    (expandedTest s Z t j H ps ys k β).submatrix (Shell.Chain.choose q id)
      (Shell.Chain.choose q id) = expandedTest s Z t j H ps xs k β := by
  let pick : EndsAt xs → EndsAt ys := Sum.map id (Sum.map q id)
  have cols (x : EndsAt xs) :
      (physicalPanel s Z t j H ys).col (pick x) = (physicalPanel s Z t j H xs).col x := by
    rcases x with a|i|(_|_)
    · rfl
    · rw [panel_col _ _ _ _ _ _ _ (by simp [pick,probe]),panel_col _ _ _ _ _ _ _ (by simp [probe])]
      simp only [pick,Sum.map_inr,Sum.map_inl,rawValue,get]
    · rfl
    · rfl
  have key (x : EndsAt xs) : collapseKey ys (pick x) = collapseKey xs x := by
    rcases x with a|i|b
    · rfl
    · simp only [collapseKey,pick,Sum.map_inr,Sum.map_inl,owner,get]
    · rfl
  have pin_eq (x : EndsAt xs) : pin s Z t j H ys (pick x) = pin s Z t j H xs x := by
    rcases x with (e|C)|i|b <;> rfl
  have root (x : EndsAt xs) : pick x = .inr (.inr false) ↔ x = .inr (.inr false) := by
    rcases x with a|i|b <;> simp [pick]
  have data (x y : EndsAt xs) :
      numeric s Z t j H ps ys k β (pick x) (pick y) = numeric s Z t j H ps xs k β x y := by
    rw [numeric,numeric,of_apply,of_apply,key,key,raw,raw,Face.Stair.Wall.entry,
      Face.Stair.Wall.entry,cols,cols]
  have small : Shell.Chain.restrict
      (installPin s Z t j H ys (numeric s Z t j H ps ys k β)) q id =
      installPin s Z t j H xs (numeric s Z t j H ps xs k β) := by
    ext x y
    change installPin s Z t j H ys (numeric s Z t j H ps ys k β) (pick x) (pick y) = _
    simp only [installPin,of_apply,pin_eq,root,data]
  have own : owner ys ∘ q = owner xs := funext fun i => congrArg Records.Pair.owner (get i)
  have stage : step ys ∘ q = step xs :=
    funext fun i => congrArg (fun p => p.index - 1) (get i)
  rw [expandedTest,physical,Shell.Chain.restrict_expanded,own,stage,small]
  rfl

end UMP.HI.PhaseLink.Reduced.Static.Join
