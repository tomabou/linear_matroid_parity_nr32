import UMP.UnitTransferStage
import UMP.UnitTransferForest

/-! # Charging forest output to stack pops at the actual transfer call -/
namespace UMP.UnitCost.Transfer
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
open UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K J F : Type} {m d n : ℕ} [Field F] [DecidableEq F] (A : PairMatrix F d n)

variable [DecidableEq K] [DecidableEq J]
    {ck : Position m → K} {rk : Position m → J} (c : Axis ck) (r : Axis rk)
    (B : Position m → Position m → F) (live : Position m → Bool)
    (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk)) (l : LayerEdges m)

def runRows :=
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
  let o := stage A idx (num ∘ rs.1) rg mask extra (fun u x => B u (cs.1 x)) b D e rows rs.2
  let saved := recover idx e l
  ((z.2,o.1.1,o.1.2.map saved),o.2)

theorem runRows_spec :
    let z := runRows A c r B live rows cols l
    let o := c.applyRows r B live rows cols l
    z.1 = o ∧ z.2 ≤ 19+10*(2*m+2)+690*o.1+62*r.scan.2.length+
      56*nnz r.scan.2 rows+9700*o.2.1 := by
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
  obtain ⟨eq,fee⟩ := stage_spec A idx (num ∘ rs.1) rg mask extra (fun u x => B u (cs.1 x))
    b D e rows rs.2
  have le : e.length ≤ z.2 := by
    rw [List.length_map]
    exact UnitPlanner.ArrayPass.retained _ _ _
  dsimp only [runRows,Axis.applyRows]
  dsimp only [e,z,D,store,b,mask,idx,rg,rs,cs,extra,s] at eq
  rw [eq]
  refine ⟨rfl,fee.trans ?_⟩
  gcongr

end UMP.UnitCost.Transfer
