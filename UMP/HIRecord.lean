import UMP.HIRecordSteps
import UMP.HIInputClosure

/-! # Recovering all forward pivot instructions on the input scheduler

The recorded traversal returns both the full terminal state and the
operations in a single run. Erasing the operations gives exactly the
previous executable result, including the number of charged pair tests.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Meter.Augmented Recorder
variable {F : Type} [Field F] [DecidableEq F] {r n N k j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

/-- Materialize the initial table once before going through the slots. -/
@[noinline] def scheduleLog {Z : Finset (Fin r)} (T : Stored.Packed F s Z) (N k : ℕ) :=
  measuredSteps (sorted (s := s) (Z := Z) (N := N)) (fill (Stored.unpack T) (N+1)) k

def recorded (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :=
  scheduleLog (Guarded.packAt A s (Blocks.active A s)) N k

/-- Newest instruction first, with exactly one event per insertion. -/
def record (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :
    List (Step2 (Vertex n r (N+1))) :=
  (recorded A s N k).1.state.2

theorem recorded_spec (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :
    erasure (recorded A s N k) = execute A s N k ∧
    Spec (setup s (Blocks.active A s) N) (chartAt A s N)
      ((execute A s N k).1.state,record A s N k) := by
  have h : Good (Spec (setup s (Blocks.active A s) N) (chartAt A s N))
      (recorded A s N k) (execute A s N k) :=
    measuredSteps_spec (sorted (s := s) (Z := Blocks.active A s) (N := N)) (chartAt A s N) k
  refine ⟨h.1,?_⟩
  rw [← h.1,erasure,forget_state]
  exact h.2

theorem record_state (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :
    replaySteps (chartAt A s N) (record A s N k) = (execute A s N k).1.state.A ∧
      (record A s N k).length = (execute A s N k).1.state.used :=
  let h := (recorded_spec A s N k).2
  ⟨h.numeric,h.length⟩

theorem record_bound (hs : Independent A s) (bound : 2*n ≤ N) (k : ℕ) :
    let z := recorded A s N k
    z.2 ≤ 3*(2*n)*r ∧ (record A s N k).length ≤ 2*n := by
  have h := metered_input hs bound k
  obtain ⟨m,_,used,lim⟩ := h.2.2.2.2.1
  have eq : (recorded A s N k).2 = (execute A s N k).2 :=
    congrArg Prod.snd (recorded_spec A s N k).1
  exact ⟨eq.trans_le h.2.1,(record_state A s N k).2.trans_le
    (used.trans ((Nat.le_add_right m _).trans lim))⟩

theorem record_hit_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (replaySteps (chartAt A s N) (record A s N k) = t.A ∧
      (record A s N k).length = t.used) ∧
    Recorder.names (record A s N k) = t.dummy ∧ (record A s N k).length ≤ 2*n := by
  have h := record_state A s N k
  have p : Recorder.names (record A s N k) = (execute A s N k).1.state.dummy :=
    (recorded_spec A s N k).2.pairs
  rw [hit] at h p
  exact ⟨h,p,(record_bound hs bound k).2⟩

theorem record_hit (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    replaySteps (chartAt A s N) (record A s N k) = t.A ∧
      (record A s N k).length = t.used :=
  (record_hit_data hs bound hit).1

theorem record_pause (done : (execute A s N k).1 = .done t) :
    replaySteps (chartAt A s N) (record A s N k) = t.A ∧
      (record A s N k).length = t.used := by
  have h := record_state A s N k
  rw [done] at h
  exact h

end UMP.HI.Reverse
