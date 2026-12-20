import UMP.HIRecordedContacts
import UMP.HIInnerDummy

/-! # Positive-cut protection at every prefix of the recorded undo list

The protected rows and columns are those of the full dummy set. Any
deleted pair is internal or external to each positive cut, so its
elimination preserves protection before the next step. The orientation
of the initial table follows separately from the actual scheduler. -/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps l u : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem Contacts.undo_retained (a : Contacts h t j ps) {p} (m : p ∈ ps)
    (no : p ∉ ps.filter ((setup s Z N).dropPivot t j)) :
    (tip p,bud p) ∈ keptPairs s Z t j := by
  rw [← names_pair,← a.src.kept]
  refine mem_pairs.mpr ⟨p,?_,rfl⟩
  exact List.mem_filter.mpr ⟨m,by
    simpa using (fun e => no (List.mem_filter.mpr ⟨m,e⟩) :
      ¬ (setup s Z N).dropPivot t j p = true)⟩

theorem Contacts.undo_protect (a : Contacts h t j ps)
    (e : ps.filter ((setup s Z N).dropPivot t j) = l ++ u) :
    Protect (cuts s Z t j) t.dummy (Pivot.run t.A l) ∧
    Pivot.Reverse t.A (l ++ u) := by
  have start : Protect (cuts s Z t j) t.dummy t.A :=
    ⟨a.walls.unique,a.walls.separate,fun H m => a.walls.fence H (mem_filter.mp m).1⟩
  refine ⟨start.run ?_,by rw [← e]; exact a.src.log.built.reverse.filtered _⟩
  intro p hp
  have m : p ∈ ps.filter ((setup s Z N).dropPivot t j) := by
    rw [e]
    exact List.mem_append.mpr (.inl hp)
  obtain ⟨old,drop⟩ := List.mem_filter.mp m
  have stored := a.src.log.mem p old
  refine ⟨stored,?_⟩
  intro H hH
  by_contra split
  exact of_decide_eq_true drop (retained_iff_positive.mpr ⟨stored,H,hH,split⟩)

variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem scheduleLog_undo_bipartite (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    Bipartite (setup s Z N).base t.A := by
  have stop := (scheduleLog_hit hit).1
  rw [schedule_normal h good] at stop
  exact (outer_data ((Coord.independent h s).mpr h.independent) bound stop).core.bi

theorem scheduleLog_undo_protect (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (e : (ds.map Step2.pivot).filter ((setup s Z N).dropPivot t j) = l ++ u) :
    Protect (cuts s Z t j) t.dummy (Pivot.run t.A l) ∧
    Pivot.Reverse t.A (l ++ u) ∧ Bipartite (setup s Z N).base t.A := by
  obtain ⟨safe,rev⟩ := (scheduleLog_contacts h good bound hit).undo_protect e
  exact ⟨safe,rev,scheduleLog_undo_bipartite h good bound hit⟩

end UMP.HI.PhaseLink.Reduced
