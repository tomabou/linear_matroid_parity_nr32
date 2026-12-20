import UMP.HIRoundFreeze

/-!
# Short scans for HI level lists

The reference scheduler has a uniform slot bound, even for sparse level
lists. Here every ascending pass tests the *current* end of its list at
each iteration. A previously retired slot can still be skipped. A new
slot appended while inspecting a contact is visible on the next test.
The two schedulers have the same state, hit witness and inspection law.
-/

namespace UMP.HI

variable {S V : Type}

theorem Result.next_assoc (z : Result S V) (f g : S → Result S V) :
    (z.next f).next g = z.next (fun t => (f t).next g) := by
  cases z <;> rfl

theorem sweep_cons (f : ℕ → S → Result S V) (n : ℕ) (s : S) :
    sweep f (n+1) s = (f 0 s).next (sweep (fun j => f (j+1)) n) := by
  induction n with
  | zero =>
    simp only [sweep, Result.next]
    cases f 0 s <;> rfl
  | succ n ih =>
    rw [sweep, ih, Result.next_assoc]
    simp only [sweep]

theorem sweep_null {f : ℕ → S → Result S V} {s : S} (n : ℕ)
    (h : ∀ i, f i s = .done s) : sweep f n s = .done s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep, ih]; exact h n

/-- Stop at the first vacant suffix. The first natural argument counts
remaining slots and the second names the next index. -/
def compact (lim : S → ℕ) (f : ℕ → S → Result S V) : ℕ → ℕ → S → Result S V
  | 0, _, s => .done s
  | n+1, i, s =>
    if i < lim s then (f i s).next (compact lim f n (i+1)) else .done s

theorem compact_eq {lim : S → ℕ} {f : ℕ → S → Result S V}
    (silent : ∀ i s, lim s ≤ i → f i s = .done s) (n i : ℕ) (s : S) :
    compact lim f n i s = sweep (fun j => f (i+j)) n s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [compact]
    split
    · rw [sweep_cons]
      simp only [Nat.add_zero]
      congr 1
      funext t
      rw [ih]
      congr 2
      funext j
      rw [show i+1+j = i+(j+1) by omega]
    · exact (sweep_null _ (fun j => silent _ s (by omega))).symm

theorem compact_zero {lim : S → ℕ} {f : ℕ → S → Result S V}
    (silent : ∀ i s, lim s ≤ i → f i s = .done s) (n : ℕ) :
    compact lim f n 0 = sweep f n := by
  funext s
  simpa using compact_eq silent n 0 s

namespace Model

/-- The list length includes previously used slots. It is independent
of the proof-only cap required for bounded termination. -/
structure Span (m : Model S V) where
  limit : S → ℕ → ℕ
  vacant : ∀ s p i, limit s p ≤ i → m.vl s p i = none

namespace Span

variable {m : Model S V} (b : Span m)

def lower (k : ℕ) :=
  compact (fun s => b.limit s k) (fun i => sweep (m.growOne k i) m.inputs) m.width 0

def upperBucket (k h : ℕ) :=
  compact (fun s => b.limit s h) (fun i =>
    compact (fun s => b.limit s (2*k+1-h)) (m.inspectOne k h i) m.width 0) m.width 0

def upper (k : ℕ) :=
  sweep (fun a => b.upperBucket k (k+1+a)) (k+1)

def round (k : ℕ) (s : S) := (b.lower k s).next (b.upper k)

def rounds (k : ℕ) := sweep b.round k

def freeze (k : ℕ) (s : S) := (b.rounds k s).next (b.lower k)

theorem lower_eq (k : ℕ) : b.lower k = m.lower k := by
  apply compact_zero
  intro i s h
  apply sweep_null
  intro j
  simp only [growOne, b.vacant s k i h]

theorem upperBucket_eq (k h : ℕ) : b.upperBucket k h = m.upperBucket k h := by
  have low (i : ℕ) :
      compact (fun s => b.limit s (2*k+1-h)) (m.inspectOne k h i) m.width 0 =
        sweep (m.inspectOne k h i) m.width := by
    apply compact_zero
    intro j s hj
    simp only [inspectOne, b.vacant s _ j hj]
    cases m.vl s h i <;> rfl
  simp only [upperBucket, low]
  apply compact_zero
  intro i s hi
  apply sweep_null
  intro j
  simp only [inspectOne, b.vacant s h i hi]

theorem upper_eq (k : ℕ) : b.upper k = m.upper k := by
  simp only [upper, upperBucket_eq, Model.upper]

theorem round_eq : b.round = m.round := by
  funext k s
  rw [round, lower_eq, upper_eq, Model.round]

theorem rounds_eq (k : ℕ) : b.rounds k = m.rounds k := by
  rw [rounds, round_eq, Model.rounds]

theorem freeze_eq (k : ℕ) : b.freeze k = m.freeze k := by
  funext s
  rw [freeze, rounds_eq, lower_eq, Model.freeze]

end Span
end Model
end UMP.HI
