import UMP.WallFoldPost
import UMP.CostHIFreeze


/-! # Supplying a single frozen form to every local computation

The wall metadata and all indexing types stay fixed. The same numerical
table goes to both direction filters, forward masks and the recovery
sweep. No list of pivots appears in the executable pass. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ}
    (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) (prev : Cache n r N F)
    (ready : State (Node n r N) F)

attribute [local instance] fiberHash fiberEq

def frozenForward (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let xs := table s Z t j H prev
  let p := beginAt s Z t j H
  let b := t.tick H
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*b+1) xs
  let route := fun i => directed s Z ready j H [] f (idx.get i).forward
  Front.pool (frontKey s Z t j H prev) route g p b l

def frozenFront (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let xs := table s Z t j H prev
  let M := memoTable s Z ready j H [] xs
  let p := beginAt s Z t j H
  let b := t.tick H
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*b+1) xs
  let z := frozenForward s Z t j H prev ready f idx
  let left := indexedLeft s Z t j H prev M z.tape
  let live := fun u =>
    if b < u ∧ u < p+l then
      z.masks[Front.back b p (u-(b+1))]?.getD (fun _ => false)
    else Sweep.foldLive M g b p left u
  ((left,live),z.events + 4*(2*xs.length+2) + (2*l+1) +
    3*(∑ i ∈ range l, (idx.get i).forward.length))

def frozenUpper (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :=
  let ys := table s Z t j H prev
  let M := ordinaryTable s Z ready j H [] ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  Probe.Sweep.directIndexedBook (foldKey s Z t j H prev) M g (t.tick H) live
    (foldArcs s Z t j H prev l) l

def frozenTapes (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let ys := table s Z t j H prev
  let M := memoTable s Z ready j H [] ys
  let b := t.tick H
  let g := recoveryGrade s Z t j H (2*b+1) ys
  let l := limit s Z t j H
  let p := beginAt s Z t j H
  let top := p+l-(b+1)
  let front := frozenFront s Z t j H prev ready f idx
  let left := front.1.1
  let pages := frozenUpper s Z t j H prev ready front.1.2 top
  let back := fun u =>
    if b < u ∧ u ≤ p+l then pages.1.1.drop (top-(u-(b+1)))
    else Sweep.record (Sweep.center g b) (foldOp s Z t j H prev M left) (u-(b+1))
  ((left,back),front.2+(pages.2+pages.1.2+Sweep.size pages.1.1) +
    (arcs f).length+top + (directWarmCost s Z t j H prev top + Sweep.Fold.linkBudget pages.1.1))

def frozenBatch (f : Stream.Frame n r N F) :=
  let l := limit s Z t j H
  if l = 0 then ([],0) else
    let ys := table s Z t j H prev
    let M := memoTable s Z ready j H [] ys
    let idx := prepare f l
    let z := frozenTapes s Z t j H prev ready f idx
    let upper := readSweep s Z t j H prev M z.1
    let left := z.1.1 l
    let out := (List.range l).map fun i =>
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions
          (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
      else upper i b.entries
    (out,z.2)

theorem frozenBatch_eq (ps : List (Frozen.Pivot (Node n r N))) (f : Stream.Frame n r N F) :
    frozenBatch s Z t j H prev (Schur.freeze s Z t j ps) f = finalBatch s Z t j H prev ps f := by
  rfl


end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse Layers
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}

section
variable (s Z t j) (ready : State (Node n r N) F)

def frozenPass : List (Wall n r N) → (Out n r N F × Archive n r N F) × ℕ
  | [] => ((⟨fun _ _ => blank,0,0,0,0,0⟩,[]),0)
  | H :: l =>
    let old := frozenPass l
    let a := old.1.1
    let f := frame s Z t j H a.cache
    let z := Join.frozenBatch s Z t j H a.cache ready f
    let values := z.1.map fun g => g.panel s Z t j H
    ((⟨fun C => if C = H then fun k => values[k-1]?.getD blank else a.cache C,
       a.slots + values.length,a.rows + f.records.length,a.anchors + f.spokes.length,
       a.wires + f.links.length,a.contacts + f.pairs.length⟩,(H,z.1) :: old.1.2),old.2+z.2)

def frozenHit : (WallOutput s Z t j × ℕ) × ℕ × ℕ :=
  let z := frozenPass s Z t j ready (scheduleWalls (cuts s Z t j))
  ((fun H => z.1.1.cache H.val,z.1.1.slots),volume s Z t j z.1,z.2)
end


theorem frozenPass_eq (l : List (Wall n r N)) :
    frozenPass s Z t j (Schur.freeze s Z t j ps) l = integrated s Z t j ps l := by
  induction l with
  | nil => rfl
  | cons H l ih =>
    dsimp only [frozenPass,integrated]
    rw [ih,Join.frozenBatch_eq]

theorem frozenHit_eq :
    frozenHit s Z t j (Schur.freeze s Z t j ps) = integratedHit s Z t j ps := by
  unfold frozenHit integratedHit
  rw [frozenPass_eq]

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
