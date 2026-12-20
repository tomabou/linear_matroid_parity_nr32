import UMP.UnitTransferRows

/-! # The support scan is already accounted for by the physical build -/
namespace UMP.UnitCost.Transfer
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
open UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K J F : Type} {m d n : ℕ} [Field F] [DecidableEq F] (A : PairMatrix F d n)

variable [DecidableEq K] {key : Position m → K} (a : Axis key)
    (B : Position m → Position m → F) (l : LayerEdges m)
    (allow mask : Position m → Bool) (es : List (K × K))

theorem supports :
    let b := a.build B allow mask es
    let r := (a.row allow mask).scan.2
    r.length+nnz r b.rows ≤ b.work := by
  dsimp only [Axis.build,Fiber.address,nnz]
  omega

def level :=
  let b := a.build B allow mask es
  let o := runRows A a (a.row allow mask) B mask b.rows b.cols l
  ((o.1,b.work),o.2)

theorem level_spec :
    let z := level A a B l allow mask es
    let p := a.step B l allow mask es
    z.1 = p ∧ z.2 ≤
      10000*((2*m+2) + p.2 + (p.1.1+p.1.2.1)) := by
  let b := a.build B allow mask es
  obtain ⟨e,c⟩ := runRows_spec A a (a.row allow mask) B mask b.rows b.cols l
  have h := supports a B allow mask es
  dsimp only [level,Axis.step]
  dsimp only [b] at e c
  rw [e]
  exact ⟨rfl,by omega⟩

end UMP.UnitCost.Transfer
