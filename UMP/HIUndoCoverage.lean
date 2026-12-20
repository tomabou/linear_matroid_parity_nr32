import UMP.HIUndoSweep
import UMP.HIUndoPrefix
import UMP.HIUndoShield
import UMP.HIUndoCuts
import UMP.HIUndoHeads

/-! # Complete sparse reverse scans at every prefix of an actual hit

All non-tip data are covered by the two lanes. A tip in the deletion
list is either already zero, the current tip, or too old to touch the
current bud. Every remaining tip belongs to the bud's bucket by the
cut protection invariant at this prefix.
-/

namespace UMP.HI.Reverse.Heads
open Dictionary Config Cover Augment Peel Frozen PhaseLink PhaseLink.Reduced Recorder Meter.Augmented
set_option synthInstance.maxSize 2048

variable {F : Type} [Field F] [DecidableEq F] {n r N k j : ℕ}
    {s : UMP.Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {T : Stored.Packed F s Z} {t : State (Node n r N) F} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))} {index : Node n r N → List (Node n r N)}

theorem undo_axis_cover (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (idx : ∀ v z, z ∈ undoTips s Z t j v → z ∈ index v)
    (l : List (Pivot (Node n r N))) (d : Step2 (Node n r N)) (q : List (Pivot (Node n r N)))
    (split : (ds.map Step2.pivot).filter ((setup s Z N).dropPivot t j) = l ++ d.pivot :: q) :
    let B := Pivot.run t.A l
    let ax := lanes (setup s Z N) ds
    ∀ z, (if d.tipRow then B z d.bud else B d.bud z) ≠ 0 →
      z = d.tip ∨ z ∈ undoAxis ax index d := by
  intro B ax z nz
  have a := scheduleLog_contacts h good bound hit
  have stop : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  obtain ⟨safe,rev,bi⟩ := scheduleLog_undo_protect h good bound hit split
  obtain ⟨_,_,_,dead,older⟩ := undo_prefix bi rev
  have src : z ∈ (if d.tipRow then ax.1 else ax.2) ∨
      ∃ p ∈ ds.map Step2.pivot, z = tip p := by
    split at nz
    · next ht =>
      rw [ite_eq_left ht]
      exact (undo_lanes h good bound stop l _ _ nz).1
    · next ht =>
      rw [ite_eq_right ht]
      exact (undo_lanes h good bound stop l _ _ nz).2
  rcases src with u|⟨p,m,rfl⟩
  · exact .inr (List.mem_append.mpr (.inl u))
  have adj : Adj B (tip p) d.bud := by
    split at nz
    · exact .inl nz
    · exact .inr nz
  by_cases del : p ∈ (ds.map Step2.pivot).filter ((setup s Z N).dropPivot t j)
  · rw [split,List.mem_append,List.mem_cons] at del
    rcases del with gone|rfl|late
    · exact (dead p gone _ adj).elim
    · exact .inl (tip_pivot d)
    · rw [←bud_pivot d] at adj
      exact (older p late adj).elim
  have kept := a.undo_retained m del
  refine .inr (List.mem_append.mpr (.inr (idx _ _ (mem_undoTips kept ?_))))
  by_cases eq : bud p = d.bud
  · exact .inl eq
  exact .inr fun H hm inside =>
    (safe.fence H hm _ (Finset.mem_filter.mp kept).1 inside _ adj).resolve_right (Ne.symm eq)

theorem undo_matrix (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (idx : ∀ v z, z ∈ undoTips s Z t j v → z ∈ index v) :
    (undoSweep (lanes (setup s Z N) ds) index ((setup s Z N).dropPivot t j)
       t.A (run T N k).1.state.2).1 = reduced (setup s Z N) t j (ds.map Step2.pivot) := by
  let c := setup s Z N
  have stop : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  have proj : (run T N k).1.state.2.map Prod.fst = ds := by rw [project,stop]
  have a : (run T N k).1.state.1 = (t,ds) := by
    rw [← (simulation T N k).1,erasure,forget_state] at stop
    exact stop
  have eq : toSteps (run T N k).1.state.2 = ds.map Step2.pivot := by rw [toSteps,proj]
  have sw := undoSweep_eq (lanes c ds) index (c.dropPivot t j) t.A (run T N k).1.state.2 []
  rw [eq,List.nil_append] at sw
  apply sw
  intro p d b q m split
  obtain ⟨_,rev,bi⟩ := scheduleLog_undo_protect h good bound hit split
  obtain ⟨_,_,fixed,_,_⟩ := undo_prefix bi rev
  refine undoStep_spec _ _ _ _ ?_ (undo_axis_cover h good bound hit idx p d q split)
  intro w hw
  have head := terminal_tips h good bound k (d,b) m
  rw [a] at head
  rw [tip_pivot] at fixed
  exact head w (fixed w hw)

end UMP.HI.Reverse.Heads
