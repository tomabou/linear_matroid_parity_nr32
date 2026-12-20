import UMP.HIRecordedTrace
import UMP.HIReducedFrameAll
import UMP.HIReducedTip

/-!
# Boundary tests indexed by the actual recorded pivots

The stopped state determines the orientation of every allocated pair.
This identifies the pivot list from the guarded certificate with the
projection of the *returned* log, including its order. Neither the tip
set nor any sorting of that set is used as a pivot list.
-/

namespace UMP.HI.Config
open Reverse.Recorder

variable {V F : Type} [Field F] {t : State V F}

/-- A tip is adjacent to its bud and never adjacent to a tip. -/
theorem TipWalls.oriented (w : TipWalls t) : Oriented t.dummy := by
  intro x y xy yx
  exact w.separate (x,y) xy (y,x) yx (w.own (x,y) xy)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config Meter.Augmented Recorder
variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Vertex n r (N+1)))}

/-- Both stop branches, with the given packed table. The count covers
pair tests and gives a separate bound on the length of the instruction log. -/
theorem scheduleLog_terminal (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (stop : (scheduleLog T N k).1.state = (t,ds)) :
    (scheduleLog T N k).2 ≤ 3*(2*n)*r ∧ ds.length ≤ 2*n ∧
      Spec (setup s Z N) (padded h (N+1)) (t,ds) ∧ TipWalls t ∧
      Log (Set.range (embed n r (N+1))) (padded h (N+1)) t (ds.map Step2.pivot) := by
  obtain ⟨erase,sp⟩ := scheduleLog_spec T N k
  rw [stop,good,fill_eq] at sp
  rw [schedule_normal h good] at erase
  have state : (execute (Coord.normal h) s N k).1.state = t := by
    rw [← erase,erasure,forget_state,stop]
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨_,bill,ctx,_,⟨m,_,used,lim⟩,_⟩ := metered_input hs bound k
  have tests : (scheduleLog T N k).2 ≤ 3*(2*n)*r :=
    (congrArg Prod.snd erase).trans_le bill
  have cap : t.used ≤ 2*n := by
    rw [← state]
    exact used.trans ((Nat.le_add_right m _).trans lim)
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have walls := TipWalls.trace (setup_bank bound) tr
  rw [state] at walls
  have both := execute_paired hs bound k
  rw [state,Coord.active h,chart_normal h good,good,fill_eq] at both
  obtain ⟨es,other,lg⟩ := both
  rw [← sp.pivots_eq other walls.oriented] at lg
  exact ⟨tests,sp.length.trans_le cap,sp,walls,lg⟩

end UMP.HI.Reverse

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

/-- The source certificate for a specified log. The only reductions are the
deletions selected by the stamps in this same stopped table. -/
theorem hit_source_of_log (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (execute A s N k).1 = .hit t j x y)
    (log : Log (Set.range (embed n r (N+1))) (padded h (N+1)) t ps) :
    Source h t j ps := by
  have hs := h.independent
  obtain ⟨clock,ins,_,st,facts⟩ := hit_frozen_input hs bound hit
  have norm := ins.normalized clock (st.deletions setup_lines.toOriginals facts.age clock log.mem)
  refine ⟨log,bipartite_run _ (outer_data hs bound hit).core.bi,
    log.realizes (starts_padded h) _ j,norm,?_,?_,(hit_full hs bound hit).2.2.2.2⟩
  · exact fun H m K g => clock.laminar H (mem_filter.mp m).1 K (mem_filter.mp g).1
  · exact fun H m => facts.blocks.covered H (mem_filter.mp m).1

theorem schedule_source_of_log (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y)
    (log : Log (Set.range (embed n r (N+1))) (padded h (N+1)) t ps) :
    Source h t j ps := by
  rw [schedule_normal h good] at hit
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨g,_⟩ := Certified.table_spec hs
  have eq : padded g (N+1) = padded h (N+1) := by
    rw [← chartAt_eq g,chart_normal h good,good,fill_eq]
  rw [← eq] at log
  have src : ∃ g : Completed (Coord.normal h) s (Blocks.active (Coord.normal h) s),
      Source g t j ps := ⟨g,hit_source_of_log g bound hit log⟩
  rw [Coord.active h] at src
  obtain ⟨_,cert⟩ := src
  exact cert.original

theorem scheduleLog_contacts (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    Contacts h t j (ds.map Step2.pivot) := by
  have stop : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  obtain ⟨_,_,_,walls,lg⟩ := scheduleLog_terminal h good bound stop
  exact ⟨schedule_source_of_log h good bound (scheduleLog_hit hit).1 lg,walls⟩

theorem scheduleLog_reads (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    ReadsAll h t j (ds.map Step2.pivot) :=
  (scheduleLog_contacts h good bound hit).reads

end UMP.HI.PhaseLink.Reduced
