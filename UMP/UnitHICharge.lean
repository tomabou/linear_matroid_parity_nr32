import UMP.UnitHIInput
import UMP.CostHIScalar

/-! # Packed HI entry points for short phases and the long suffix

The charged exit program runs in each guarded merge of the same search
as the sparse numerical update. Projections preserve the complete original
outcomes, witnesses, journals and counters, including unsuccessful scans.
The final summand charges the exits only, not the maintenance of their
three input fields or the materialization of the two suffixes.
-/
namespace UMP.UnitCost.HIFork
open HI HI.Reverse HI.Reverse.Heads HI.Meter.Augmented Dictionary Augment Cover
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

/-- A single call returns the original lane and edit counts together
with the fork bill. This is the long branch's search interface. -/
def schedule (T : Stored.Packed F s Z) (k : ℕ) :=
  let z := search T (2*n+r) k
  let t := z.1.state
  ((erasure (erasure (erasure z)),t.2.2),t.1.2)

/-- Short phases also retain the directed journal, including both heads. -/
def recorded (T : Stored.Packed F s Z) (k : ℕ) :=
  let z := search T (2*n+r) k
  let t := z.1.state
  (((erasure (erasure (erasure z)),12*t.2.2.1+35*t.2.2.2),t.1.1.2),t.1.2)

omit [DecidableEq F] in
theorem name_bound (ad : Admissible A) :
    816*(n*2+(r+(2*n+r+1)*2)) ≤ 11424*n := by
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have := ad.1
  omega

theorem schedule_eq (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (k : ℕ) :
    let z := schedule T k
    z.1 = Online.schedule T (2*n+r) k ∧ z.2 ≤ 11424*n := by
  obtain ⟨eq,same,bill⟩ := search_eq h good (Nat.le_add_right (2*n) r) k
  refine ⟨?_,bill.trans (name_bound ad)⟩
  dsimp only [schedule,Online.schedule]
  have work := congrArg Prod.snd same
  dsimp only [flat] at work
  rw [eq,work]

theorem recorded_eq (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (k : ℕ) :
    let z := recorded T k
    z.1 = Cells.recorded T (2*n+r) k ∧ z.2 ≤ 11424*n := by
  obtain ⟨eq,same,bill⟩ := search_eq h good (Nat.le_add_right (2*n) r) k
  refine ⟨?_,bill.trans (name_bound ad)⟩
  dsimp only [recorded,Cells.recorded,Online.record]
  have work := congrArg Prod.snd same
  have heads := congrArg Prod.fst same
  dsimp only [flat] at work heads
  rw [eq,work,heads]

theorem schedule_spec (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (k : ℕ) :
    let z := schedule T k
    z.1.1 = scheduleLog T (2*n+r) k ∧ z.1.2.1 ≤ 8*(n*r) ∧ z.1.2.2 ≤ 30*(n*r) ∧
      z.2 ≤ 11424*n := by
  obtain ⟨eq,bill⟩ := schedule_eq ad h good k
  dsimp only
  rw [eq]
  obtain ⟨same,visits,edits⟩ := Online.schedule_spec h good ad.1 (Nat.le_add_right (2*n) r) k
  exact ⟨same,visits,edits,bill⟩

theorem recorded_spec (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (k : ℕ) :
    let z := recorded T k
    let u := (Online.search T (2*n+r) k).1.state
    z.1.1.1 = scheduleLog T (2*n+r) k ∧ z.1.2 = u.1.2 ∧ z.1.1.2 ≤ 1146*(n*r) ∧
      z.2 ≤ 11424*n ∧
      ∃ w, Cells.Transcript (setup s Z (2*n+r)) (fill (Stored.unpack T) (2*n+r+1))
        z.1.2 u.1.1.1.A u.2.1 w ∧ w ≤ z.1.1.2 := by
  obtain ⟨eq,bill⟩ := recorded_eq ad h good k
  dsimp only
  rw [eq]
  obtain ⟨same,heads,fee,tr⟩ := Cells.recorded_spec h good ad.1 (Nat.le_add_right (2*n) r) k
  exact ⟨same,heads,fee,bill,tr⟩

end UMP.UnitCost.HIFork
