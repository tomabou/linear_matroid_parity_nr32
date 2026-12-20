import UMP.WallVisibleNames
import UMP.WallRecoverNames
import UMP.WallRecoverScan

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-!
Numbering of the full table's band. Several physical positions can have
the same key. The image in the packet is nevertheless exactly the probe
vector of every position at the requested grade, including invisible ones.
-/
open Records.Plan Shell.Chain

abbrev Pos (xs : List (Records.Pair n r N F)) := Probe.Position xs.length

def ofPos (xs : List (Records.Pair n r N F)) : Pos xs → PortID n r N
  | .inl a => label (xs.get a,false)
  | .inr (.inl a) => label (xs.get a,true)
  | .inr (.inr _) => .helper

theorem pos_end {xs : List (Records.Pair n r N F)} {a : Pos xs}
    (grade : recoveryGrade s Z t j H (k+1) xs a = beginAt s Z t j H + (k+1)) :
    ∃ x : End n r N F, x.1 ∈ xs ∧ (side x).grade = beginAt s Z t j H + (k+1) ∧
      label x = ofPos xs a ∧ recoveryColumn s Z t j H xs a = (side x).value := by
  rcases a with i|i|(_|_)
  · exact ⟨(xs.get i,false),xs.get_mem i,grade,rfl,rfl⟩
  · exact ⟨(xs.get i,true),xs.get_mem i,grade,rfl,rfl⟩
  · rw [recoveryGrade] at grade; omega
  · rw [recoveryGrade] at grade; omega

end UMP.HI.PhaseLink.Reduced.Static.Visible
