import UMP.WallFoldPacked
import UMP.WallForwardFused

/-! # A single execution of the fused forward driver and sparse upper book

The lower output is an ordered physical predecessor tape. Its stored
winners supply the live bits of the upper transfer. Counters include
the sparse support builder, the stored continuation links, dictionary
calls, array operations of the forward drive and failed descriptor tests.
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

def directTapes (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let ys := table s Z t j H prev
  let M := memoTable s Z t j H ps ys
  let b := t.tick H
  let g := recoveryGrade s Z t j H (2*b+1) ys
  let l := limit s Z t j H
  let p := beginAt s Z t j H
  let top := p+l-(b+1)
  let front := fusedFront s Z t j H prev ps f idx
  let left := front.1.1
  let pages := cachedIndexedBook s Z t j H prev ps front.1.2 top
  let back := fun u =>
    if b < u ∧ u ≤ p+l then pages.1.1.drop (top-(u-(b+1)))
    else Sweep.record (Sweep.center g b) (foldOp s Z t j H prev M left) (u-(b+1))
  ((left,back),front.2+(pages.2+pages.1.2+Sweep.size pages.1.1) +
    (arcs f).length+top + (warmCost s Z t j H prev top + Sweep.Fold.linkBudget pages.1.1))

def directBatch (f : Stream.Frame n r N F) :=
  let l := limit s Z t j H
  if l = 0 then ([],0) else
    let ys := table s Z t j H prev
    let M := memoTable s Z t j H ps ys
    let idx := prepare f l
    let z := directTapes s Z t j H prev ps f idx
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


private theorem direct_cost {b l e c u w d m v : ℕ}
    (hi : l ≤ 2*j) (pos : l ≠ 0) (top : u ≤ l)
    (front : v ≤ 4+9*(2*m+2)+(2*(2*m+2)+5)*l+12*e)
    (back : b ≤ (3+34*u)*(2*m+2)+312*e)
    (fits : d ≤ b) (warm : w ≤ 100*u*(2*m+2) + 100*(2*e))
    (linked : c ≤ 4*u*(2*m+2)+17*d) :
    v+b+2*e+u+(w+c) ≤ (500+4000*j)*(m+l)+7000*e := by
  have more : (63+716*u+2*l)*(2*m+2) ≤ (63+1436*j)*(2*(m+l)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have step : 4+5*l+u ≤ 10*(m+l) := by omega
  nlinarith only [front,back,fits,warm,linked,more,step,Nat.zero_le (j*(m+l)),
    Nat.zero_le (m+l),Nat.zero_le e]

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem directBatch_spec :
    let log := ds.map Step2.pivot
    let f := Stream.frame s Z t j H prev
    let z := directBatch s Z t j H prev log f
    z.1 = Stream.Prune.batch s Z t j (foldSweep s Z t j log) H prev f ∧
    z.2 ≤ (500+4000*j)*(f.records.length+limit s Z t j H) +
        7000*(f.pairs.length+f.spokes.length+f.links.length) := by
  intro log f z

  let l := limit s Z t j H
  let p := beginAt s Z t j H
  let b := t.tick H
  let top := p+l-(b+1)
  let ys := table s Z t j H prev
  let M := memoTable s Z t j H log ys
  let idx := prepare f l
  let front := fusedFront s Z t j H prev log f idx
  let live := front.1.2
  let pages := indexedBook s Z t j H prev log live top
  have fast := cachedIndexedBook_eq h good bound hit cut valid
  constructor
  · refine Eq.trans ?_ (foldedBatch_eq h good bound hit cut valid)
    dsimp only [z,directBatch,foldedBatch]
    split
    · rfl
    · have eq := fusedFront_eq h good bound hit cut valid
      have old := indexedLeft_eq h good bound hit cut valid
      have flags := flagTape_eq h good bound hit cut valid
      dsimp only at eq old flags
      dsimp only [directTapes,foldedTapes,log,f]
      rw [fast,eq,old,flags]
  · have hi : l ≤ 2*j := by
      have c := logged_tick_lt h good bound hit cut
      have w := limit_clock (scheduleLog_contacts h good bound hit) good bound hit cut
      unfold l; omega
    have up : top ≤ l := by
      have le : p ≤ b := (recovery_layout h good bound hit cut valid
        (xs := ys) (fun _ m => m) (k := l) le_rfl).ph
      unfold top; omega
    have link : Sweep.Fold.linkBudget pages.1.1 ≤ 4*top*(2*ys.length+2)+17*Sweep.size pages.1.1 := by
      dsimp only [pages,log]
      rw [(upper_total h good bound hit cut valid live top).1]
      exact Sweep.Fold.linkBudget_le _ _ _
    have warm := warmCost_le s Z t j H prev top
    rw [arcs_length] at warm
    have old := (upper_total h good bound hit cut valid live top).2
    have fee := fusedFront_le s Z t j H prev log f
    have fits : Sweep.size pages.1.1 ≤ pages.2 + pages.1.2 + Sweep.size pages.1.1 :=
      Nat.le_add_left _ _
    dsimp only [z,directBatch]
    split
    · exact Nat.zero_le _
    · next pos =>
      dsimp only [directTapes,log]
      rw [fast,arcs_length]
      exact direct_cost hi pos up fee old fits warm link

end UMP.HI.PhaseLink.Reduced.Static.Join
