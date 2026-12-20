import UMP.UnitArrayForest
import UMP.UnitFoldEdges

/-!
# Upper transfer with scalar addresses throughout

The grade and mask are part of the row key. A source and its reverse
are decoded through a single array prepared before expanding copies.
`K` will be the ordinal of the port, never the field vector itself.
-/
namespace UMP.UnitFold
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096

variable {F K J X : Type} {m : ℕ}
variable [Field F] [DecidableEq F] [DecidableEq K] [DecidableEq J]
    (ck : Position m → K) (rk : Position m → J) (B : Position m → Position m → F)
    (live : Position m → Bool)
    (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk)) (l : LayerEdges m)

def reconnect (es : List (Idx ck × Idx ck)) (l : LayerEdges m) :=
  let idx := address ck
  let ds := oriented (Twins.project (tag ck) (input l))
  let a := Batch.fillTable idx (tag ck) es ds
  fun e : Edge (Idx ck) (Position m) =>
    let old := a[(idx e.x).val]?.join.getD ⟨(),(),e.i,e.j⟩
    (⟨old.i,old.j,e.i,e.j⟩ : Edge (Position m) (Position m))

theorem reconnect_eq [Hashable K] (es : List (Idx ck × Idx ck)) :
    reconnect ck es l = linkedBack ck es l := by
  simp only [reconnect,address_eq,linkedBack]

def applyRows :=
  let s := tag ck
  let rg := groups rk
  let lookup := rep ck
  let mask := live ∘ rg.rep
  let b := label F mask
  let D := load ck (fun x => (cols x).filterMap (toLive F mask))
  let z := UnitPlanner.ArrayPass.sparseEdges (address ck) D (Twins.published s (input l))
  let e := z.1.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ rg.rep (tag rk u))
  let o := merge rg mask extra (fun u x => B u (lookup x)) b D e rows (ids rk)
  let saved := reconnect ck e l
  (z.2,o.1,o.2.map saved)

theorem applyRows_eq [Hashable K] [Hashable J] :
    applyRows ck rk B live rows cols l = loadedWith ck rk B live rows cols l := by
  rw [loadedWith_eq]
  have eg : (groups rk).rep = rep rk := rfl
  have inj : Function.Injective (address ck) := by rw [address_eq]; exact physicalID_inj ck
  simp only [applyRows,UnitPlanner.ArrayPass.sparse_eq _ inj,Prod.map_fst,Prod.map_snd,id_eq,load_eq,eg,rep_eq,ids_eq,reconnect_eq,merge_eq,
    UnitPlanner.sparseEdges_eq,UnitPlanner.project,runLinked]
  rw [groups_eq]
  rfl

section
variable (key : Position m → K) (allow mask : Position m → Bool) (es : List (K × K))

def build :=
  let rk := rowKey key allow mask
  let left := rep rk
  let right := rep key
  let rs := ids rk
  let cs := ids key
  let hits := locate (fun y x => B (left y) (right x)) (fun y => y.val.1)
    (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1) (fun _ => true) rs cs es
  let z := Fiber.address rs cs (address rk) (address key) hits
  (⟨z.1,z.2.1,3*(rs.length+cs.length)+6*es.length+hits.length+7*z.2.2⟩ :
    Fiber.Output (Idx rk) (Idx key))

theorem build_eq [Hashable K] :
    build B key allow mask es = directIndex key allow mask B es := by
  simp only [build,locate_eq,directIndex,ids_eq,fastKeys_eq,address_eq,
    Fiber.buildDirect,firstCopy_eq,rep_eq]

def step :=
  let b := build B key allow mask es
  let o := applyRows key (rowKey key allow mask) B mask b.rows b.cols l
  (o,b.work)

theorem step_eq [Hashable K] :
    step B l key allow mask es = directIndexed key allow mask B es l := by
  simp only [step,build_eq,applyRows_eq,directIndexed]

end
end UMP.UnitFold
