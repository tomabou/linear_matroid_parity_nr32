import UMP.WallRecoverTrim
import UMP.WallRecoverMenu
import UMP.WallBandsTrim

/-! # One shared sweep per wall, from physical contacts to restored paths

The upper tape stores retained links and their ordered physical
predecessors. It never computes the graph of all physical pairs.
Neither selecting a terminal grade nor restoring an edge rebuilds a
previous transfer. The equality below also accounts for the order of
the physical records, including the tie breaking in both searches. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i k : ℕ}

local instance : DecidableEq (Records.Port n r N F) := portEq

section
variable (s Z t j H prev ps)

def sweepTapes (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) :=
  let h := t.tick H
  let g := recoveryGrade s Z t j H (2*h+1) (table s Z t j H prev)
  Sweep.shelf M g h (beginAt s Z t j H) (limit s Z t j H)

theorem sweep_left (k d : ℕ) :
    let xs := table s Z t j H prev
    let M := ordinaryTable s Z t j H ps xs
    let a := recoveryGrade s Z t j H k xs
    (sweepTapes s Z t j H prev M).1 d =
      (forward (expandedTest s Z t j H ps xs k 0) a (indexed a) (beginAt s Z t j H) d).history := by
  dsimp only [sweepTapes]
  rw [Sweep.left_eq,Sweep.leftRows,reuse_forward s Z t j H ps _ k,ordinaryTable_eq _ _ _ _ _ _ _ k]

theorem sweep_right (high : t.tick H < beginAt s Z t j H + k) :
    let xs := table s Z t j H prev
    let M := ordinaryTable s Z t j H ps xs
    let a := recoveryGrade s Z t j H k xs
    let p := beginAt s Z t j H
    let h := t.tick H
    (sweepTapes s Z t j H prev M).2 (p+k) =
      Sweep.saved (expandedTest s Z t j H ps xs k 0) a h p (p+k-(h+1)) := by
  dsimp only [sweepTapes]
  rw [← ordinaryTable_eq]
  apply Sweep.shelf_eq _ _ _ (ordinary_row s Z t j H ps _) (ordinary_col s Z t j H ps _)
  · rintro (u|u|(_|_)) ne
    · rfl
    · rfl
    · rfl
    · exact (ne rfl).elim
  · rw [Probe.test,recoveryGrade]
    omega
  · rw [Probe.test,recoveryGrade]
    omega

def readSweep (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F)
    (tapes : (ℕ → List (Links (Fin (table s Z t j H prev).length))) ×
      (ℕ → Sweep.Pages (table s Z t j H prev).length)) :=
  let ys := table s Z t j H prev
  let read := lookupArray ys
  let wall := Stream.frame s Z t j H prev
  fun i (es : List (Arc n r N F)) =>
    let p := beginAt s Z t j H
    let f := p+(i+1)
    let b := 2*t.tick H+1-f
    let a := recoveryGrade s Z t j H (i+1) ys
    let left := tapes.1 (b-p)
    let right := tapes.2 f
    let positions := ((left.headD []).map Prod.fst).filter fun u => decide (a u = b ∧ u ≠ test _)
    let xy := Sweep.current right
    let key := addressAt s Z t j H prev i
    let rows := distinctBy key positions
    let ids := lookupArray rows
    let rep := offsets (repPos s Z t j H prev i)
    let col := scatter (key ∘ ids) (key ∘ rep)
      ((fun u x => M u (rep x)) ∘ ids) (Stream.Bands.endpoints wall) es
    let ends := highEnds s Z t j H prev i
    let owner := projectPos s Z t j H prev i
    let edges := Visible.highEdges prev ends xy owner
    let restore := fun u v w =>
      backtrack left u ++ Sweep.follow (f-(t.tick H+1)) right v w
    let path := Visible.highPath prev ends rows xy owner
      (fun u v w => (restore u v w).map read)
    (Visible.packet s Z t j H prev ends col edges path).prune.2

theorem readSweep_eq (high : t.tick H < beginAt s Z t j H + (i+1))
    (es : List (Arc n r N F)) :
    let M := ordinaryTable s Z t j H ps (table s Z t j H prev)
    readSweep s Z t j H prev M (sweepTapes s Z t j H prev M) i es =
      sweptSlim s Z t j H prev ps i es := by
  dsimp only [readSweep]
  rw [sweep_right s Z t j H prev ps high,sweep_left s Z t j H prev ps (i+1),
    ordinaryTable_eq _ _ _ _ _ _ _ (i+1)]
  simp only [sweptSlim,swept,sweepEdges,Sweep.solve,Sweep.current_saved,Sweep.follow_saved,
    lookupArray_eq,offsets_eq]
  rfl

end

def sharedSweep (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) : Packet.Make n r N F :=
  fun H prev f =>
    let ys := table s Z t j H prev
    let l := limit s Z t j H
    let M := memoTable s Z t j H ps ys
    let tapes := sweepTapes s Z t j H prev M
    let upper := readSweep s Z t j H prev M tapes
    let left := tapes.1 l
    let idx := prepare f l
    fun k =>
      let i := k-1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions
          (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
      else upper i b.entries

theorem sharedSweep_eq : sharedSweep s Z t j ps = sweepTrim s Z t j ps := by
  funext H prev f k
  dsimp only [sharedSweep,sweepTrim]
  rw [memoTable_eq]
  split
  · rw [sweep_left s Z t j H prev ps 0]
    rfl
  · exact readSweep_eq s Z t j H prev ps (not_le.mp ‹_›) _

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open PhaseLink.Reduced

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

def sharedSweepGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.sharedSweep s Z t j ps

theorem sharedSweepGraph_eq : sharedSweepGraph F n r = sweepGraph F n r := by
  funext s Z j t ps
  exact Static.Join.sharedSweep_eq

theorem sharedSweepGraph_models (A : PairMatrix F r n) :
    ModelsAtHits A (sharedSweepGraph F n r) := by
  rw [sharedSweepGraph_eq]
  exact sweepGraph_models A

theorem sharedSweepGraph_required (A : PairMatrix F r n) :
    Required A (install (sharedSweepGraph F n r)) := ModelsAtHits.required (sharedSweepGraph_models A)

end UMP.HI.Face.Stair.Logged.Compact
