import UMP.WallFrontTape
import UMP.WallRecoverOnList

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {ps : List (Frozen.Pivot (Node n r N))} {prev : Cache n r N F}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}

section
variable (s Z t j H ps prev)

def rowAt (k : ℕ) :=
  let ys := table s Z t j H prev
  let a := recoveryGrade s Z t j H 0 ys
  forward (expandedTest s Z t j H ps ys 0 0) a (indexed a) (beginAt s Z t j H) k

end

end UMP.HI.PhaseLink.Reduced.Static.Join
