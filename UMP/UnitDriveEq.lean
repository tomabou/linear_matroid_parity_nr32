import UMP.UnitFrontDrive
import UMP.UnitBinsEq

/-! # Equality of both numbered edge streams -/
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
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream
attribute [local instance] Join.fiberEq Join.fiberHash

namespace Here
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem reversed (l : ℕ) :
    upperArcs B p (read B D p (Records.table s Z t j (B.atlas.set p) prev).length)
      (arcs B D p) l = Join.foldArcs s Z t j (B.atlas.set p) prev l := by
  funext i
  have e := w.back_eq l i
  simp only [bin] at e
  simp only [upperArcs,Join.foldArcs,w.stamp,← e,List.map_map]
  exact List.map_congr_left fun _ m => w.pair_eq h good big hit (in_bin m)

omit good big hit in
theorem kept_eq (i l : ℕ) :
    let H := B.atlas.set p
    let es := nextBin B p l (arcs B D p) i
    let f := Stream.frame s Z t j H prev
    let val := Join.arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot))) f
    (kept B D p es).map (unfoldArc s Z t j prev B D p) =
      (((Bands.prepare f l).get i).forward).filter fun a => decide (val a ≠ 0) := by
  intro H es f val
  have ne := w.next_eq l i
  change es.map _ = ((Bands.prepare f l).get i).forward at ne
  rw [← ne,List.filter_map,kept]
  apply congrArg
  apply List.filter_congr
  intro e me
  rw [(w.arc_spec (in_bin me)).2.2.2]
  rfl

theorem directed (i l : ℕ) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let es := nextBin B p l (arcs B D p) i
    let m := (Records.table s Z t j H prev).length
    let r := Front.encode ((positions m).map (Join.frontKey s Z t j H prev))
    let a := Join.directed s Z t j H (ds.map Step2.pivot) f ((Bands.prepare f l).get i).forward
    ((kept B D p es).map (pair (read B D p m))).map (Prod.map Fin.val Fin.val) =
      (a.map (Prod.map r r)).map (Prod.map Fin.val Fin.val) := by
  intro H f es m r a
  have e := w.kept_eq h i l
  dsimp only [H,f,es,m,r,a,Join.directed]
  rw [← e]
  simp only [List.map_map]
  apply List.map_congr_left
  intro u mu
  exact w.pair_eq h good big hit (in_bin (List.mem_filter.mp mu).1)

theorem descended :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    descend B D p (read B D p _) (arcs B D p) l =
      Join.fusedPass s Z t j H prev (ds.map Step2.pivot) f (Bands.prepare f l) := by
  simp only [descend,Join.fusedPass,Front.pool,Sweep.cells_eq,w.start,← w.stamp,w.levels]
  apply drive_congr
  · simp
  · intro x; exact w.number_at h good big hit x
  · intro i; exact w.directed h good big hit i _

end Here
end UMP.UnitWall
