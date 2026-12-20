import UMP.WallFoldBook
import UMP.WallForwardFlags

/-! # One forward scan and one backward scan shared by all terminal tests

The same two tapes that supply the charged events also supply the physical
records read by the panel solver. The fallback branch in the tape reader
is for totality outside the range of the batch.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

open Shell.Chain.Probe
attribute [local instance] fiberHash
section
variable (s Z t j H prev ps)

def foldedTapes (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let ys := table s Z t j H prev
  let M := memoTable s Z t j H ps ys
  let b := t.tick H
  let g := recoveryGrade s Z t j H (2*b+1) ys
  let l := limit s Z t j H
  let p := beginAt s Z t j H
  let top := p+l-(b+1)
  let front := forwardTape s Z t j H prev ps f idx
  let left := indexedLeft s Z t j H prev M front.1
  let flags := flagTape s Z t j H prev ps f idx left top
  let pages := indexedBook s Z t j H prev ps flags.1 top
  let back := fun u =>
    if b < u ∧ u ≤ p+l then pages.1.1.drop (top-(u-(b+1)))
    else Sweep.record (Sweep.center g b) (foldOp s Z t j H prev M left) (u-(b+1))
  ((left,back),front.2+flags.2+(pages.2+pages.1.2+Sweep.size pages.1.1) +
    (arcs f).length+top)

def foldedBatch (f : Stream.Frame n r N F) :=
  let l := limit s Z t j H
  if l = 0 then ([],0) else
    let ys := table s Z t j H prev
    let M := memoTable s Z t j H ps ys
    let idx := prepare f l
    let z := foldedTapes s Z t j H prev ps f idx
    let upper := readSweep s Z t j H prev M z.1
    let left := z.1.1 l
    let out := (List.range l).map fun i =>
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions
          (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
      else upper i b.entries
    (out,z.2)

end

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem foldedTapes_eq :
    let log := ds.map Step2.pivot
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let M := memoTable s Z t j H log (table s Z t j H prev)
    (foldedTapes s Z t j H prev log f (prepare f l)).1 =
      foldTapes s Z t j H prev M := by
  intro log f l M
  let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
  let p := beginAt s Z t j H
  let top := p+l-(t.tick H+1)
  let left := Sweep.lower M g (t.tick H) p l
  let live := Sweep.foldLive M g (t.tick H) p left
  have front := indexedLeft_eq h good bound hit cut valid
  have flags := flagTape_eq h good bound hit cut valid left
  have pages := (upper_total h good bound hit cut valid live top).1
  change indexedLeft s Z t j H prev M
    (forwardTape s Z t j H prev log f (prepare f l)).1 = left at front
  change (flagTape s Z t j H prev log f (prepare f l) left top).1 = live at flags
  change (indexedBook s Z t j H prev log live top).1.1 =
    Sweep.record (Sweep.center g (t.tick H)) (foldOp s Z t j H prev M left) top at pages
  dsimp only [foldedTapes]
  rw [front,flags,pages]
  refine Prod.ext rfl ?_
  funext u
  dsimp only [foldTapes,adaptTapes,Sweep.Adapt.shelf]
  by_cases e : t.tick H < u ∧ u ≤ p+l
  · have hi : t.tick H < beginAt s Z t j H + limit s Z t j H := e.1.trans_le e.2
    rw [ite_eq_left e,ite_eq_left hi,ite_eq_left e]
  · rw [ite_eq_right e,ite_eq_right e]

theorem foldedBatch_eq :
    let log := ds.map Step2.pivot
    let f := Stream.frame s Z t j H prev
    (foldedBatch s Z t j H prev log f).1 =
      Stream.Prune.batch s Z t j (foldSweep s Z t j log) H prev f := by
  intro log f
  dsimp only [foldedBatch]
  split
  · next e => simp [Stream.Prune.batch,e]
  · rw [foldedTapes_eq h good bound hit cut valid]
    rfl

end UMP.HI.PhaseLink.Reduced.Static.Join
