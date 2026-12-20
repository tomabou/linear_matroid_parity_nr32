import UMP.UnitAxisMerge

/-! # Two physical scans and a direct lookup for every recovered edge -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

variable [DecidableEq K] [DecidableEq J]
    {ck : Position m → K} {rk : Position m → J} (c : Axis ck) (r : Axis rk)
    [Field F] [DecidableEq F] (B : Position m → Position m → F)
    (live : Position m → Bool) (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk))
    (l : LayerEdges m)

@[macro_inline] def recover (idx : Idx ck → Fin (2*m+2)) (es : List (Idx ck × Idx ck)) (l : LayerEdges m) :=
  let ds := oriented (Twins.project (tag ck) (input l))
  let a := Batch.fillTable idx (tag ck) es ds
  fun e : Edge (Idx ck) (Position m) =>
    let old := a[(idx e.x).val]?.join.getD ⟨(),(),e.i,e.j⟩
    (⟨old.i,old.j,e.i,e.j⟩ : Edge (Position m) (Position m))

def Axis.applyRows :=
  let s := tag ck
  let cs := c.scan
  let rs := r.scan
  let rg := r.dir rs rfl
  let idx := num ∘ cs.1
  let mask := live ∘ rg.rep
  let b := label F mask
  let store := stash idx (fun x => (cols x).filterMap (toLive F mask)) cs.2
  let D := store.get ∘ idx
  let z := UnitPlanner.ArrayPass.sparseEdges idx D (Twins.published s (input l))
  let e := z.1.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ rg.rep (tag rk u))
  let o := transfer idx (num ∘ rs.1) rg mask extra (fun u x => B u (cs.1 x)) b D e rows rs.2
  let saved := recover idx e l
  (z.2,o.1,o.2.map saved)

theorem Axis.applyRows_eq [Hashable K] [Hashable J] :
    c.applyRows r B live rows cols l = UnitFold.applyRows ck rk B live rows cols l := by
  have ci : Function.Injective (num ∘ rep ck) := by
    change Function.Injective (address ck)
    rw [address_eq]; exact physicalID_inj ck
  have ri : Function.Injective (num ∘ rep rk) := by
    change Function.Injective (address rk)
    rw [address_eq]; exact physicalID_inj rk
  dsimp only [Axis.applyRows]
  rw [Axis.dir_eq]
  simp only [scan_eq,stash_eq _ ci,
    transfer_eq _ _ _ _ _ _ _ _ _ _ _ ci ri]
  rfl

end UMP.UnitFold.Packed
