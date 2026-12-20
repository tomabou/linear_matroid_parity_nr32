import UMP.UnitHighEq
import UMP.UnitStar

/-!
# The complete terminal menu of a wall

The names, entry buckets and two maps of witness pointers are prepared
once before the length loop. The numerical table used by the upper
graph is a direct-address lookup into the nonzero descriptors.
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
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream
attribute [local instance] Join.fiberEq Join.fiberHash

@[macro_inline] def menuWith [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (m : ℕ) (z : Sheets m) (f : Fin m → Ticket n r N)
    (all : List (Arc n r N)) (M : Matrix (Position m) (Position m) F) :=
  let a := (B.info p).start
  let b := p.1
  let l := (B.info p).room
  let ns := board B D p l
  let entries := entryBin B p l all
  let links := parents z.front.tape.history
  let rear := joints z.back.1.1
  fun i : ℕ =>
    let target := a+(i+1)
    let v := (ns i).length
    let vs := vertex (ns i) v
    if target ≤ b then
      low B D p f (z.left l (i+1)) (links.drop (l-(i+1))) v vs
    else
      let c := 2*b+1-target-a
      let d := target-(b+1)
      let top := a+l-(b+1)
      high B D p f i M (z.left l c) (z.right a l b target)
        (trail (links.drop (l-c))) (trace d (rear.drop (top-d))) (entries i) v vs

@[macro_inline] def menu [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (m : ℕ) (z : Sheets m) :=
  let f := read B D p m
  let es := arcs B D p
  menuWith B D p m z f es (matrix B D p f es)

namespace Here
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem menu_low
    (low : Records.beginAt s Z t j (B.atlas.set p)+(i+1) ≤ t.tick (B.atlas.set p)) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let idx := Bands.prepare f l
    let E := (idx.get i).positions
    let ys := Records.table s Z t j H prev
    let r := explain s Z t j H prev B.atlas D
    let z := histories B D p ys.length
    let t' := Join.finalTapes s Z t j H prev (ds.map Step2.pivot) f idx
    (menu B D p ys.length z i).display r = Visible.star s Z t j H prev E
      (Join.selectRoute prev ys ((t'.1.1 l).drop (l-(i+1))) E) := by
  intro H f l idx E ys r z t'
  have last : z.front.tape.history = t'.1.1 l := by
    have e : z.left l l = t'.1.1 l := w.left h good big hit (i := l) le_rfl
    simpa only [Sheets.left,Nat.sub_self,List.drop_zero] using e
  have eq := w.low_eq l i (z.left l (i+1))
    ((parents z.front.tape.history).drop (l-(i+1))) (trail_drop _ _)
  have lo : (B.info p).start+(i+1) ≤ p.1 := by rw [w.start,← w.stamp]; exact low
  dsimp only [menu,menuWith]
  rw [ite_eq_left lo,w.room,w.count,← last]
  exact eq

theorem menu_high (hi : i < limit s Z t j (B.atlas.set p))
    (highLevel : t.tick (B.atlas.set p) < Records.beginAt s Z t j (B.atlas.set p)+(i+1)) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let idx := Bands.prepare f l
    let ys := Records.table s Z t j H prev
    let r := explain s Z t j H prev B.atlas D
    let z := histories B D p ys.length
    let log := ds.map Step2.pivot
    let t' := Join.finalTapes s Z t j H prev log f idx
    let M := Join.memoTable s Z t j H log ys
    (menu B D p ys.length z i).display r =
      Join.readSweep s Z t j H prev M t'.1 i (idx.get i).entries := by
  intro H f l idx ys r z log t' M
  let a := Records.beginAt s Z t j H
  let b := t.tick H
  let goal := a+(i+1)
  let c := 2*b+1-goal-a
  have le : c ≤ l := by dsimp [c,goal,a,b,H,l]; omega
  have ub : goal ≤ a+l := Nat.add_le_add_left hi _
  let es := entryBin B p l (arcs B D p) i
  have e := w.high_eq h good big hit i (es := es) (fun _ me => in_bin me) t'.1
  have left : z.left l c = t'.1.1 c := w.left h good big hit le
  have right : z.right a l b goal = t'.1.2 goal := w.right h good big hit highLevel ub
  have e1 : trail ((parents z.front.tape.history).drop (l-c)) = backtrack (t'.1.1 c) :=
    (trail_drop _ _).trans (congrArg backtrack left)
  have e2 : trace (goal-(b+1)) ((joints z.back.1.1).drop (a+l-(b+1)-(goal-(b+1)))) =
      Sweep.follow (goal-(b+1)) (t'.1.2 goal) :=
    (trace_drop _ _ _).trans (congrArg (Sweep.follow _) right)
  have e3 : es.map (unfoldArc s Z t j prev B D p) = (idx.get i).entries := w.entry_eq l i
  have ha : (B.info p).start = a := w.start
  have hb : p.1 = b := w.stamp.symm
  have hl : (B.info p).room = l := w.room
  have no : ¬a+(i+1) ≤ b := not_le.mpr highLevel
  dsimp only [menu,menuWith]
  rw [ha,hb,hl,ite_eq_right no,w.count,left,right,e1,e2,w.matrix_eq h good big hit,← e3]
  unfold M
  rw [Join.memoTable_eq]
  exact e

end Here
end UMP.UnitWall
