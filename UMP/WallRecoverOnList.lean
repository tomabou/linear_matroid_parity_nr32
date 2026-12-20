import UMP.WallJoinMatrix
import UMP.WallRecoverNames
import UMP.WallRecoverScan

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {k : ℕ}

section
variable (s Z t j H ps xs k)

abbrev recovery (z : Node n r N ⊕ Node n r N → F) :=
  Probe.Recovered (expandedTest s Z t j H ps xs k 0) (recoveryGrade s Z t j H k xs)
    Probe.swap (Probe.anchor _) (Probe.test _) (t.tick H)
    (beginAt s Z t j H) (beginAt s Z t j H+k) (recoveryVector s Z t j H k xs) z

variable [DecidableEq F]

def recoverList :=
  Probe.scan (expandedTest s Z t j H ps xs k 0) (recoveryGrade s Z t j H k xs)
    (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H+k)
    (recoveryVector s Z t j H k xs)

end

end UMP.HI.PhaseLink.Reduced.Static.Join
