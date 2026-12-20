import UMP.UnitSheets
import UMP.UnitDriveEq

/-! # Ordered readout of the two physical histories -/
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

def histories [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (m : ℕ) :=
  let f := read B D p m
  let es := arcs B D p
  let M := matrix B D p f es
  sheets B D p f es M

namespace Here
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem front :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let z := histories B D p (Records.table s Z t j H prev).length
    z.front = Join.fusedPass s Z t j H prev (ds.map Step2.pivot) f (Bands.prepare f l) := by
  simp only [histories,sheets,w.room,w.descended h good big hit]

theorem back :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let top := Records.beginAt s Z t j H + l - (t.tick H+1)
    let live := (Join.fusedFront s Z t j H prev (ds.map Step2.pivot) f (Bands.prepare f l)).1.2
    let z := histories B D p (Records.table s Z t j H prev).length
    z.back = Join.directIndexedBook s Z t j H prev (ds.map Step2.pivot) live top := by
  simp only [histories,sheets,UnitFold.Packed.Axis.book_eq,w.room,w.start,← w.stamp,w.descended h good big hit,
    w.matrix_eq h good big hit,w.reversed h good big hit,w.keys h good big hit,w.levels,
    Join.directIndexedBook,← UnitFold.book_eq]
  apply book_congr
  intro i le
  simp only [Join.fusedFront,ite_eq_left (show t.tick (B.atlas.set p) < t.tick (B.atlas.set p)+1+i ∧
    t.tick (B.atlas.set p)+1+i < Records.beginAt s Z t j (B.atlas.set p)+
      limit s Z t j (B.atlas.set p) by omega)]
  rfl

theorem left (hi : i ≤ limit s Z t j (B.atlas.set p)) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let z := histories B D p (Records.table s Z t j H prev).length
    z.left l i = (Join.finalTapes s Z t j H prev (ds.map Step2.pivot) f
      (Bands.prepare f l)).1.1 i := by
  simp only [Sheets.left,w.front h good big hit,Join.finalTapes,Join.fusedFront,Join.indexedLeft,
    ite_eq_left hi]

theorem right (lo : t.tick (B.atlas.set p) < i)
    (hi : i ≤ Records.beginAt s Z t j (B.atlas.set p) + limit s Z t j (B.atlas.set p)) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let z := histories B D p (Records.table s Z t j H prev).length
    z.right (Records.beginAt s Z t j H) l (t.tick H) i =
      (Join.finalTapes s Z t j H prev (ds.map Step2.pivot) f (Bands.prepare f l)).1.2 i := by
  simp only [Sheets.right,w.back h good big hit,Join.finalTapes,ite_eq_left (And.intro lo hi)]

end Here
end UMP.UnitWall
