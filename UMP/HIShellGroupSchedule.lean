import UMP.HIShellGroupGrade
import UMP.HIGradeBalance

/-! # The root levels under the packed dictionary scheduler -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

theorem schedule_levels [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) {k : ℕ} {x y : Node n r N}
    (hit : (schedule T N k).1 = .hit t j x y) : GoodLevels s Z t j := by
  rw [schedule_normal h good] at hit
  have all := input_level ((Coord.independent h s).mpr h.independent) bound hit
  rw [Coord.active h] at all
  exact all

end UMP.HI.PhaseLink.Reduced
