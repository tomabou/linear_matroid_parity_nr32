import UMP.WallDormantDecodeFront
import UMP.WallDormantDecodeLinks
import UMP.WallFoldRun
import UMP.WallFiberNames

/-! # Reconnect projected edges via a linear-size witness array

Each retained source has at most one target.  Index that target by the
physical representative of the source.  A single reverse scan through
the projected input, in the specified orientation order, then installs
the first matching physical witness.  Parallel and reversed edges are
allowed, and the lookup agrees even if no witness is found. -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins LinkIndex
variable {K : Type} [DecidableEq K] {m : ℕ}

namespace Batch
variable {C U T : Type} [DecidableEq C] {n : ℕ}
    (code : C → Fin n) (key : U → C) (p : Array (Option (Fin n)))

def install (l : List (Edge T U)) :=
  l.foldr (fun e z => touch p (code (key e.j)) (code (key e.i)) e z) (Array.replicate n none)

omit [DecidableEq C] in
theorem install_size (l : List (Edge T U)) :
    (install code key p l).size = n := by
  induction l with
  | nil => simp [install]
  | cons e l ih =>
    unfold install at *
    rw [List.foldr_cons,touch_size,ih]

theorem install_get (inj : Function.Injective code) {x y : C}
    (registered : matchesEdge p (code y) (code x)) (l : List (Edge T U)) :
    (install code key p l)[(code x).val]? = some (Twins.lookup key l (x,y)) := by
  induction l with
  | nil => simp [install,Twins.lookup]
  | cons e l ih =>
    change (touch p (code (key e.j)) (code (key e.i)) e (install code key p l))[_]? = _
    rw [touch_get registered _ _ _ (install_size _ _ _ _)]
    simp only [inj.eq_iff,
      Twins.lookup,Function.update_apply,Prod.mk.injEq]
    by_cases yes : x = key e.i ∧ y = key e.j
    · simp [yes.1,yes.2]
    · rw [ite_eq_right yes,ite_eq_right (fun a => yes ⟨a.2.symm,a.1.symm⟩),ih]

def fillTable (es : List (C × C)) (l : List (Edge T U)) :=
  let edges := es.map fun a => (code a.2,code a.1)
  install code key (parents n edges) l

theorem fillTable_get (inj : Function.Injective code)
    {x y : C} {es : List (C × C)} (nd : (es.map Prod.fst).Nodup)
    (mem : (x,y) ∈ es) (l : List (Edge T U)) :
    (fillTable code key es l)[(code x).val]?.join = Twins.lookup key l (x,y) := by
  let edges := es.map fun a => (code a.2,code a.1)
  have unique : (edges.map Prod.snd).Nodup := by
    simpa only [edges,List.map_map,Function.comp_def] using nd.map inj
  have m : (code y,code x) ∈ edges := List.mem_map_of_mem mem
  rw [fillTable,install_get code key _ inj ((parents_iff unique).mpr m)]
  rfl
end Batch

variable [Hashable K] (ck : Position m → K)

def num (u : Position m) : Fin (2*m+2) := ⟨Trace.code u,Trace.code_lt u⟩

def physicalID : Idx ck → Fin (2*m+2) := num ∘ firstCopy ck

theorem physicalID_inj : Function.Injective (physicalID ck) := by
  rw [physicalID,firstCopy_eq]
  intro u v eq
  have id : pick ck u = pick ck v := Trace.code_injective (congrArg Fin.val eq)
  exact Subtype.ext ((pick_val ck u).symm.trans ((congrArg ck id).trans (pick_val ck v)))

def linkedBack (es : List (Idx ck × Idx ck)) (l : LayerEdges m) :=
  let id := physicalID ck
  let ds := oriented (Twins.project (tag ck) (input l))
  let a := Batch.fillTable id (tag ck) es ds
  fun e : Edge (Idx ck) (Position m) =>
    let old := a[(id e.x).val]?.join.getD ⟨(),(),e.i,e.j⟩
    (⟨old.i,old.j,e.i,e.j⟩ : Edge (Position m) (Position m))

theorem linkedBack_eq {es : List (Idx ck × Idx ck)} {e : Edge (Idx ck) (Position m)}
    (l : LayerEdges m) (nd : (es.map Prod.fst).Nodup) (mem : (e.x,e.y) ∈ es) :
    linkedBack ck es l e = back ck l e := by
  dsimp only [linkedBack]
  rw [Batch.fillTable_get _ _ (physicalID_inj ck) nd mem]
  rfl

end UMP.Shell.Chain.Probe.Sweep.Fold
