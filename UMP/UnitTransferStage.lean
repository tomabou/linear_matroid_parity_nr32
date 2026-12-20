import UMP.UnitTransferBatch

/-! # Matching the candidate field of the physical transfer -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

open Shell Shell.Beta Shell.HubCut
variable {P Q Y : Type} {v : ℕ} (pos : C → Fin w) (idx : Q → Fin v)
    (g : Groups P Q) (active : Q → Bool) (extra : List P) (B : P → C → F) (b : Q → Y → F)
    (d : C → List (ActiveRows b id)) (es : List (C × C)) (S : Q → List C) (rows : List Q)

/-- The projection of recovered edges is unchanged. This component
accounts for the preceding two pivot passes and all inactive queries. -/
def stage :=
  let L := B ∘ g.rep
  let z := execute A (restrict L id b) d pos es L S rows
  ((candidates d es z.1,Packed.project idx active g extra z.1.traces),z.2)

theorem stage_spec :
    let z := stage A pos idx g active extra B b d es S rows
    let o := Packed.transfer pos idx g active extra B b d es S rows
    z.1 = o ∧ z.2 ≤ 19+10*w+690*es.length+62*rows.length+56*nnz rows S+9700*o.1 := by
  let L := B ∘ g.rep
  obtain ⟨e,c⟩ := execute_spec A (restrict L id b) d pos es L S rows
  dsimp only [stage]
  unfold L at e
  rw [e]
  exact ⟨rfl,c⟩

end UMP.UnitCost.Transfer
