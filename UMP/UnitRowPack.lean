import UMP.UnitForestCost

/-!
# Writing the rows of one wall

The inner arrays contain the selected supports in order. An out-of-range
request reads the blank entry. A length test and one indexed read suffice
even if the menu is empty or the request is zero.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.TreeBasis HI.Face.Stair.Layout Stream
variable [DecidableEq F]

omit [DecidableEq F] in
theorem agrees_blank : Agrees (#[] : Row n r N F) blank := by
  constructor
  · rfl
  · exact List.nodup_nil
  · simp
  · simp

def harvest (D : Bank n r N F) (l : ℕ) (gs : List (Graph n r N F)) :=
  let z := gs.map (fun g => g.solve D l)
  let a := (z.map Prod.fst).toArray
  (fun k : ℕ => a[k-1]?.getD #[],(z.map Prod.snd).sum)

namespace Here
variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem in_menu {g : Graph n r N F} (m : g ∈ (serve B D p).1) :
    ∃ i, 0 < i ∧ (g.display (explain s Z t j (B.atlas.set p) prev B.atlas D)).Represents
      s Z t j (ds.map Step2.pivot) (B.atlas.set p) prev i := by
  have me := List.mem_map_of_mem (f:=fun g : Graph n r N F => g.display (explain s Z t j (B.atlas.set p) prev B.atlas D)) m
  rw [w.served_eq h good big hit,Prune.batch] at me
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp me
  refine ⟨i+1,Nat.succ_pos _,?_⟩
  rw [← eq]
  exact Join.foldSweep_models h good big hit _ w.cut _ w.ready (i+1) (Nat.succ_pos _)
    (List.mem_range.mp mi)

theorem harvest_eq (k' : ℕ) :
    let H := B.atlas.set p
    let f := frame s Z t j H prev
    let v := Join.finalBatch s Z t j H prev (ds.map Step2.pivot) f
    let ys := v.1.map fun g => g.panel s Z t j H
    Agrees ((harvest D (B.info p).room (serve B D p).1).1 k') (ys[k'-1]?.getD blank) := by
  dsimp only [harvest]
  rw [← (w.served h good big hit).1]
  simp only [List.map_map,Function.comp_def,List.getElem?_toArray,List.getElem?_map]
  cases e : (serve B D p).1[k'-1]? with
  | none => exact agrees_blank
  | some g =>
    have m := List.mem_of_getElem? e
    obtain ⟨i,pos,rep⟩ := w.in_menu h good big hit m
    exact w.agrees (w.safe m) rep pos _

end Here
end UMP.UnitWall
