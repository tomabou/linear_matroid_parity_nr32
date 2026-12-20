import UMP.HIRecordedContacts
import UMP.HIMergeSolver

/-!
# Opening a short phase by one logged call

A miss closes the empty segment. A hit must be in the last allowed
round and provides a shortest witness, the actual oriented pivot list,
and a reduced boundary test for every proposal on this layer.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Cover Finset Augment Reverse Layers

variable {F : Type} [Field F] [DecidableEq F] {n r N a j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem scheduleLog_empty (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (done : (scheduleLog T N (a+1)).1 = .done (t,ds)) :
    Segment A s (a+1) ([],s) := by
  have stop := (scheduleLog_done done).1
  rw [schedule_normal h good] at stop
  have rd := (pause_input ((Coord.independent h s).mpr h.independent) bound stop).2.2.2.2
  exact ⟨(Coord.ready h _ _).mp rd,rfl,fun tail => tail⟩

/-- The erased hit is retained for use by all invariants stated for
the uninstrumented scheduler. It is not a second call in the program. -/
theorem scheduleLog_open (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N (a+1)).1 = .hit (t,ds) j x y) :
    j = a ∧ (schedule T N (a+1)).1 = .hit t a x y ∧
    Contacts h t a (ds.map Step2.pivot) ∧ ReadsAll h t a (ds.map Step2.pivot) ∧
    Shortest A s (project s t x y) ∧ distance s (project s t x y) = 2*a+1 ∧
    Completed A (project s t x y) (Z \ spent (t.path x ++ t.path y)) := by
  have sig := (scheduleLog_hit hit).1
  obtain ⟨sh,g,_⟩ := Carry.schedule_hit h good bound sig
  have erased := sig
  rw [schedule_normal h good] at erased
  have hs := (Coord.independent h s).mpr h.independent
  have len : distance s (project s t x y) = 2*j+1 := (hit_shape hs bound erased).2
  have lt := (hit_ready hs bound erased).1
  have le := rd.2 _ sh.1
  have eq : j = a := by omega
  subst j
  have c := scheduleLog_contacts h good bound hit
  exact ⟨rfl,sig,c,c.reads,sh,len,g⟩

end UMP.HI.PhaseLink.Reduced
