import UMP.WallFoldFrameCost
import UMP.WallFiberCost
import UMP.WallCrossMassBudget

/-! # Charged sparse transfers with shared representatives and direct witnesses

Run only the fast book, including its stored continuation indices. The
reference transfer is used in the proof of erasure. -/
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

def packedTapes (f : Stream.Frame n r N F) (idx : Index n r N F) :=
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
  let pages := cachedIndexedBook s Z t j H prev ps flags.1 top
  let back := fun u =>
    if b < u ∧ u ≤ p+l then pages.1.1.drop (top-(u-(b+1)))
    else Sweep.record (Sweep.center g b) (foldOp s Z t j H prev M left) (u-(b+1))
  ((left,back),front.2+flags.2+(pages.2+pages.1.2+Sweep.size pages.1.1) +
    (arcs f).length+top + (warmCost s Z t j H prev top + Sweep.Fold.linkBudget pages.1.1))

def packedBatch (f : Stream.Frame n r N F) :=
  let l := limit s Z t j H
  if l = 0 then ([],0) else
    let ys := table s Z t j H prev
    let M := memoTable s Z t j H ps ys
    let idx := prepare f l
    let z := packedTapes s Z t j H prev ps f idx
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

private theorem fixed_cost {b l e c u w d v : ℕ}
    (hi : l ≤ 2*j) (pos : l ≠ 0) (top : u ≤ l)
    (base : b ≤ (27+160*j)*(v+l)+354*e)
    (fits : d ≤ b) (warm : w ≤ 100*u*(2*v+2) + 100*(2*e))
    (linked : c ≤ 4*u*(2*v+2)+17*d) :
    b+(w+c) ≤ (500+4000*j)*(v+l)+7000*e := by
  have more : 104*u*(2*v+2) ≤ 208*j*(2*(v+l)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have rem : 0 ≤ j*(v+l) := Nat.zero_le _
  nlinarith only [base,fits,warm,linked,more,rem,Nat.zero_le (v+l),Nat.zero_le e]

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem packedBatch_spec :
    let log := ds.map Step2.pivot
    let f := Stream.frame s Z t j H prev
    let z := packedBatch s Z t j H prev log f
    z.1 = Stream.Prune.batch s Z t j (foldSweep s Z t j log) H prev f ∧
    z.2 ≤ (500+4000*j)*(f.records.length+limit s Z t j H) +
        7000*(f.pairs.length+f.spokes.length+f.links.length) := by
  intro log f z
  have same := foldedBatch_eq h good bound hit cut valid
  have old := foldedBatch_le h good bound hit cut valid
  have fast := cachedIndexedBook_eq h good bound hit cut valid
  constructor
  · refine Eq.trans ?_ same
    simp only [z,packedBatch,foldedBatch,packedTapes,foldedTapes,log,fast]
    split <;> rfl
  · let l := limit s Z t j H
    let p := beginAt s Z t j H
    let b := t.tick H
    let top := p+l-(b+1)
    let ys := table s Z t j H prev
    let M := memoTable s Z t j H log ys
    let idx := prepare f l
    let left := indexedLeft s Z t j H prev M (forwardTape s Z t j H prev log f idx).1
    let live := (flagTape s Z t j H prev log f idx left top).1
    let pages := indexedBook s Z t j H prev log live top
    have hi : l ≤ 2*j := by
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
    dsimp only [z,packedBatch]
    split
    · exact Nat.zero_le _
    · next pos =>
      have orig : (foldedTapes s Z t j H prev log f idx).2 ≤
          (27+160*j)*(f.records.length+l)+354*(f.pairs.length+f.spokes.length+f.links.length) := by
        dsimp only [foldedBatch] at old
        rw [ite_eq_right pos] at old
        exact old
      have fits : Sweep.size pages.1.1 ≤ (foldedTapes s Z t j H prev log f idx).2 := by
        dsimp only [foldedTapes]
        exact ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      dsimp only [packedTapes,log]
      rw [fast]
      exact fixed_cost hi pos up orig fits warm link

end UMP.HI.PhaseLink.Reduced.Static.Join
