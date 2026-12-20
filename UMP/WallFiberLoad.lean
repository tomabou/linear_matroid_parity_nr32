import UMP.WallFiberWarm
import UMP.WallCrossMassLinked

/-! # Reusing representatives, column filters and the physical edge index -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
set_option synthInstance.maxSize 4096
variable {F K J : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    [DecidableEq J] [Hashable J] {m : ℕ}
    (ck : Position m → K) (rk : Position m → J)
    (B : Position m → Position m → F) (live : Position m → Bool)
    (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk))
    (l : LayerEdges m)

def loadedWith :=
  letI : Hashable (Idx ck) := positionHash ck
  let s := tag ck
  let rg := fastGroup rk
  let rep := firstCopy ck
  let mask := live ∘ rg.rep
  let b := label F mask
  let D := warm ck (fun x => (cols x).filterMap (toLive F mask))
  let z := Planner.thin D (Twins.published s (input l))
  let e := z.state.es.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ rg.rep (tag rk u))
  let o := Twins.run rg mask extra (fun u x => B u (rep x)) b D e rows (fastKeys rk)
  let saved := linkedBack ck e l
  (z.pinnedPops+z.freePops,o.1,o.2.map saved)

theorem loadedWith_eq : loadedWith ck rk B live rows cols l = runLinked ck rk B live rows cols l := by
  unfold loadedWith
  rw [positionHash_eq,fastGroup_eq,firstCopy_eq]
  simp only [warm_eq,fastKeys_eq]
  rfl

end UMP.Shell.Chain.Probe.Sweep.Fold
