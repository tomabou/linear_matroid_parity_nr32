import UMP.UnitBoundary
import UMP.UnitPrefixTarget
import UMP.UnitRestoreRun

/-!
# Handoff from actual pseudocode arrays to the arbitrary-depth solver

There is no basis construction in the handoff. The scalar core receives
only the arrays produced by the length-three sweep. The decoder checks
the row lengths and reconstructs the occurrence lists in linear time.
The remaining unpriced operations are internal to scalarRun, not part
of the interface. Its search and graph counts are not scalar costs.
-/
namespace UMP.UnitCost.Handoff
open Augment Dictionary Dictionary.Three Root.UnitStep.Stack
open HI HI.Face.Stair.Logged HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q} {B δ : ℝ}
    {A : PairMatrix F r n} {x : Front.State F} {t : UnitBatch.Output F r n}
    {v : Batch.Output F r n}

omit [DecidableEq F] in
theorem decode_spec (ad : Admissible A) (m : Prefix.Matches v x) :
    let u := UnitSecond.decode r n x.2.1
    u.1 = ⟨v.chosen,v.active,v.table⟩ ∧ u.2 ≤ 100*(n+r+1) := by
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  rw [m.1]
  exact UnitSecond.decode_spec _ (by have := ad.1; omega)

/-- Report the separately identified scalar charges, without making an
unpriced search into a Code instruction. Only the proof needs the per-phase list of charges. -/
structure Report where
  bits : Array Bool
  opening : ℕ
  transfer : ℕ
  repair : ℕ
  output : ℕ
  exits : ℕ

def Report.covered (z : Report) := z.opening + z.transfer + z.repair + z.output + z.exits

def finish (R : Rect.Seed F q k) (hq : 2 ≤ q) (A : PairMatrix F r n) (x : Front.State F) (w : ℕ) :
    Report :=
  let u := UnitSecond.decode r n x.2.1
  let a := Boundary.rounds.run A ()
  let z := scalarRun R hq a.1 2 u.1.table
  let m := CostSets.scatterSet z.1
  ⟨m.1.toArray,w,u.2+6+a.2,z.2.1,m.2.length,z.2.2⟩

theorem output_spec (s : Selection n) :
    let a := CostSets.scatterSet s
    a.1.toArray.size = n ∧ selected n a.1.toArray = s ∧ a.2.length ≤ 7*n+2 := by
  refine ⟨by simp,?_,CostSets.scatterSet_le s⟩
  ext i
  simpa [selected] using CostSets.scatterSet_bit s i

theorem finish_spec (ad : Admissible A) (m : Prefix.Matches v x)
    (one : UnitBatch.Result A t) (three : Batch.Result A t.chosen t.active v)
    (rate : Rate R hq B δ) (pos : 0 < B) (d : 0 ≤ δ) (w : ℕ) :
    let y := finish R hq A x w
    y.bits.size = n ∧ (∃ l, Route A ∅ l (selected n y.bits)) ∧
    y.opening = w ∧ y.transfer + y.output ≤ 200*(n+r+1) ∧
    y.exits ≤ (longLayer r - 2 + (r/2+1))*(11424*n) ∧
    (y.repair:ℝ) ≤ allowance n r (12*B+560) δ * (5*Real.sqrt r*Cost.logFactor r) +
      13*Carry.longCost n r B δ := by
  obtain ⟨same,le⟩ := decode_spec ad m
  obtain ⟨l,seg,_,_⟩ := three.1
  obtain ⟨h,eq⟩ := three.2.1
  have last : 2 + (longLayer r - 2) = longLayer r := by unfold longLayer; omega
  let z := scalarLoop R hq (longLayer r-2) 2 v.table
  have rd : Layers.Ready A 2 v.chosen := seg.ready
  obtain ⟨_,_,_,_,p,path,_,_⟩ := scalarLoop_spec R hq rate pos d ad h eq rd le_rfl last
  obtain ⟨_,rep⟩ := scalarLoop_repair R hq rate pos d ad h eq rd le_rfl last
  obtain ⟨actual,charge,bill⟩ := scalarRun_spec R hq rate pos d ad h eq rd le_rfl last
  have tail := seg.join path
  obtain ⟨initial,start⟩ := one.1.prefix (independent_empty A)
  have route := start.join tail
  obtain ⟨sz,out,fee⟩ := output_spec z.1.1.1.1.suffixRun.last
  dsimp only [finish]
  obtain ⟨count,price⟩ := Boundary.rounds_spec A ad.1
  rw [same,count]
  dsimp only
  rw [actual,charge]
  refine ⟨sz,⟨initial ++ (l ++ p),?_⟩,rfl,?_,bill,?_⟩
  · rw [out]
    exact route
  · change (UnitSecond.decode r n x.2.1).2 + 6 + (Boundary.rounds.run A ()).2 +
        (CostSets.scatterSet z.1.1.1.1.suffixRun.last).2.length ≤ _
    omega
  · rw [Nat.cast_add]
    exact rep

end UMP.UnitCost.Handoff
