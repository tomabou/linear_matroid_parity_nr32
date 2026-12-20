import UMP.WallTrim
import UMP.WallRecoverFast

/-! # Pruned packets with shared deterministic tapes

Read a single array of exit supports and a single pair of predecessor
histories for the entire wall. Within one terminal graph, the reached row
IDs are deduplicated once. The lookup table of representatives is reused
by the address and profile readers. The equality holds for all input
frames, not just those produced by a successful search. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i k : ℕ}

@[macro_inline] def offsets {α : Type} {m : ℕ} (f : Fin m → α) : Fin m → α :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

theorem offsets_eq {α : Type} {m : ℕ} (f : Fin m → α) : offsets f = f := by
  funext i
  simp [offsets]

local instance : DecidableEq (Records.Port n r N F) := portEq

section
variable (s Z t j H prev ps)

def readTrim (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F)
    (paths : ℕ → List (Links (Fin (table s Z t j H prev).length)) ×
      List (Joins (Fin (table s Z t j H prev).length))) :=
  let ys := table s Z t j H prev
  let read := lookupArray ys
  let wall := Stream.frame s Z t j H prev
  fun i (es : List (Arc n r N F)) =>
    let p := beginAt s Z t j H
    let f := p+(i+1)
    let b := 2*t.tick H+1-f
    let a := recoveryGrade s Z t j H (i+1) ys
    let pair := paths i
    let positions := ((pair.1.headD []).map Prod.fst).filter fun u => decide (a u = b ∧ u ≠ test _)
    let xy := ((pair.2.headD []).map Prod.fst).filter fun e => decide (a e.1 = f ∧ a e.2 = f)
    let key := addressAt s Z t j H prev i
    let rows := distinctBy key positions
    let ids := lookupArray rows
    let rep := offsets (repPos s Z t j H prev i)
    let col := scatter (key ∘ ids) (key ∘ rep)
      ((fun u x => M u (rep x)) ∘ ids) (Stream.Bands.endpoints wall) es
    let ends := highEnds s Z t j H prev i
    let owner := projectPos s Z t j H prev i
    let edges := Visible.highEdges prev ends xy owner
    let path := Visible.highPath prev ends rows xy owner
      (fun u v w => (backtrack pair.1 u ++ traceRear pair.2 (v,w)).map read)
    (Visible.packet s Z t j H prev ends col edges path).prune.2

theorem readTrim_eq (high : t.tick H < beginAt s Z t j H + (i+1))
    (es : List (Arc n r N F)) :
    readTrim s Z t j H prev (ordinaryTable s Z t j H ps (table s Z t j H prev))
      (preparePaths s Z t j H prev ps).2 i es = slim s Z t j H prev ps i es := by
  dsimp only [readTrim]
  rw [prepare_high s Z t j H prev ps high,ordinaryTable_eq _ _ _ _ _ _ _ (i+1)]
  simp only [slim,pruned,backEdges,linksAt,← backward_now,lookupArray_eq,offsets_eq]
  rfl

end

def sharedTrim (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) : Packet.Make n r N F :=
  fun H prev f =>
    let ys := table s Z t j H prev
    let l := limit s Z t j H
    let M := memoTable s Z t j H ps ys
    let tapes := prepareUsing s Z t j H prev M
    let upper := readTrim s Z t j H prev M tapes.2
    let idx := prepare f l
    fun k =>
      let i := k-1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions
          (selectRoute prev ys (tapes.1.drop (l-(i+1))) b.positions)
      else upper i b.entries

theorem sharedTrim_eq : sharedTrim s Z t j ps = trim s Z t j ps := by
  funext H prev f k
  dsimp only [sharedTrim,trim]
  rw [memoTable_eq,← preparePaths]
  split
  · rw [prepare_left]
    rfl
  · exact readTrim_eq s Z t j H prev ps (not_le.mp ‹_›) _

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open PhaseLink.Reduced

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

def sharedTrimGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.sharedTrim s Z t j ps

theorem sharedTrimGraph_eq : sharedTrimGraph F n r = trimGraph F n r := by
  funext s Z j t ps
  exact Static.Join.sharedTrim_eq

end UMP.HI.Face.Stair.Logged.Compact
