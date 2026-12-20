import UMP.WallRecordTable
import UMP.WallProbeSideEntries

namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan

open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {prev : Cache n r N F} {xs : List (Pair n r N F)}

section
variable (s Z t j H k xs)

def recoveryGrade : V (Fin xs.length) Bool → ℕ
  | .inl i => (xs.get i).enter.grade
  | .inr (.inl i) => (xs.get i).exit.grade
  | .inr (.inr false) => beginAt s Z t j H
  | .inr (.inr true) => 2*t.tick H+1-(beginAt s Z t j H+k)

def recoveryColumn : V (Fin xs.length) Bool → Node n r N ⊕ Node n r N → F
  | .inl i => (xs.get i).enter.value
  | .inr (.inl i) => (xs.get i).exit.value
  | .inr (.inr false) => (anchor s Z t j H).value
  | .inr (.inr true) => 0

def recoveryVector (i : V (Fin xs.length) Bool) :=
  Named.maskedVector (stageMask s Z t j H k) (recoveryColumn s Z t j H xs i)

end

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
