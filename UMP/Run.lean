import UMP.Problem

/-!
# Execution semantics of a shortest-gain loop

The metric counts real pairs. A gain may replace previously selected pairs.
Each successful iteration records the actual new selection; the last call is
part of the trace even when no pair is selected.
-/

namespace UMP

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
variable {s t : Selection n}

/-- Partial specification for a single call. -/
def NextSpec (A : PairMatrix F r n) (s : Selection n) : Option (Selection n) → Prop
  | none => ¬∃ t, Gain A s t
  | some t => Shortest A s t

/-- An extensional account of one run, with one entry per success. -/
inductive Route (A : PairMatrix F r n) : Selection n → List (Selection n) → Selection n → Prop where
  | halt {s : Selection n} (hi : Independent A s) (hn : ¬∃ t, Gain A s t) : Route A s [] s
  | advance {s t u : Selection n} {l : List (Selection n)} (hi : Independent A s) (step : Shortest A s t)
      (rest : Route A t l u) : Route A s (t :: l) u

namespace Route

variable {l : List (Selection n)}

theorem optimal (h : Route A s l t) : Optimal A t := by
  induction h with
  | halt hi hn => exact (optimal_iff_no_gain hi).2 hn
  | advance _ _ _ ih => exact ih

theorem length (h : Route A s l t) : t.card = s.card + l.length := by
  induction h with
  | halt => simp
  | advance _ h _ ih => rw [ih, h.1.2, List.length_cons]; omega

theorem capacity (h : Route A s l t) : 2 * (s.card + l.length) ≤ r := by
  rw [← h.length]
  exact h.optimal.1.bound

theorem valid (h : Route A s l t) : ∀ u ∈ l, Independent A u := by
  induction h with
  | halt => simp
  | advance _ h _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · exact e ▸ h.1.1
    · exact ih u e

end Route

/-- The explicit fuel counts successful steps that may still be taken.
Zero fuel is permitted only when dimension alone proves optimality. -/
def drive (next : Selection n → Option (Selection n)) :
    ℕ → Selection n → List (Selection n) × Selection n
  | 0, s => ([], s)
  | k+1, s =>
    match next s with
    | none => ([], s)
    | some t => let tail := drive next k t; (t :: tail.1, tail.2)

theorem drive_route (next : Selection n → Option (Selection n))
    (spec : ∀ u, Independent A u → NextSpec A u (next u))
    {k : ℕ} (hi : Independent A s) (hk : r < 2 * (s.card + k + 1)) :
    Route A s (drive next k s).1 (drive next k s).2 := by
  induction k generalizing s with
  | zero =>
    exact Route.halt hi ((optimal_iff_no_gain hi).1 (hi.saturated (by omega)))
  | succ k ih =>
    have h := spec s hi
    rw [drive]
    cases he : next s with
    | none =>
      rw [he] at h
      exact Route.halt hi h
    | some t =>
      rw [he] at h
      change Shortest A s t at h
      exact Route.advance hi h (ih h.1.1 (by have := h.1.2; omega))

theorem drive_start (next : Selection n → Option (Selection n))
    (spec : ∀ u, Independent A u → NextSpec A u (next u)) :
    Route A ∅ (drive next (r / 2 + 1) ∅).1 (drive next (r / 2 + 1) ∅).2 :=
  drive_route next spec (independent_empty A) (by omega)

end UMP
