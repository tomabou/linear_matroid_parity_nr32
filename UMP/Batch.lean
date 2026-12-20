import UMP.Growth

/-!
# Blocking shortest gains with a fixed start

The inner search may reject changes touching an already used pair before
testing linear independence. It must test the final selection in full.
The loop theorem is generic in this search. A fully executable exhaustive
implementation below instantiates the search on all sizes.
-/

namespace UMP.Batch
open scoped symmDiff
variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s t u v : Selection n} {d k : ℕ}

/-- A phase advances exactly by unused labels. -/
def Eligible (A : PairMatrix F r n) (s t : Selection n) (d : ℕ) (u : Selection n) :=
  distance t u = d ∧ Disjoint (s ∆ t) (t ∆ u) ∧ Gain A t u

theorem eligible_iff (h : Phase A s t k d) :
    Eligible A s t d u ↔ Gain A t u ∧ distance t u = d := by
  constructor
  · exact fun a => ⟨a.2.2, a.1⟩
  · rintro ⟨g,e⟩
    exact ⟨e, (consecutive h g e).1, g⟩

abbrev Search (n : ℕ) := Selection n → Selection n → ℕ → Option (Selection n)

def Complete (A : PairMatrix F r n) (find : Search n) : Prop :=
  ∀ ⦃s t k d⦄, Phase A s t k d →
    match find s t d with
    | none => ∀ u, ¬Eligible A s t d u
    | some u => Eligible A s t d u

def loop (find : Search n) (s : Selection n) (d : ℕ) :
    ℕ → Selection n → List (Selection n) × Selection n
  | 0, t => ([], t)
  | f+1, t =>
    match find s t d with
    | none => ([], t)
    | some u =>
      let tail := loop find s d f u
      (u :: tail.1, tail.2)

/-- Prefix of a shortest route. The last state must admit no further
gain at the current length. This is stronger than exhaustion of a list. -/
structure Closed (A : PairMatrix F r n) (s t : Selection n) (k d : ℕ)
    (l : List (Selection n)) (v : Selection n) : Prop where
  phase : Phase A s v (k + l.length) d
  card : v.card = t.card + l.length
  blocked : ∀ u, Gain A v u → d < distance v u
  join : ∀ {z rest}, Route A v rest z → Route A t (l ++ rest) z

theorem stop (h : Phase A s t k d) (hn : ∀ u, ¬Eligible A s t d u) :
    Closed A s t k d [] t := by
  refine ⟨h, rfl, ?_, fun a => a⟩
  exact fun _ hu => h.strictly_later (comparison A)
    (fun u g e => hn u ((eligible_iff h).2 ⟨g, e⟩)) hu

theorem loop_spec {find : Search n} (hc : Complete A find) (h : Phase A s t k d)
    {fuel : ℕ} (hf : r < 2 * (t.card + fuel + 1)) :
    Closed A s t k d (loop find s d fuel t).1 (loop find s d fuel t).2 := by
  induction fuel generalizing k t with
  | zero =>
    refine stop h (fun u hu => ?_)
    have := hu.2.2.1.bound
    have := hu.2.2.2
    omega
  | succ f ih =>
    have hx := hc h
    rw [loop]
    cases he : find s t d with
    | none =>
      rw [he] at hx
      exact stop h hx
    | some u =>
      rw [he] at hx
      change Eligible A s t d u at hx
      obtain ⟨_,hp,hs⟩ := consecutive h hx.2.2 hx.1
      have hg := hx.2.2.2
      have hz := ih hp (by omega)
      refine ⟨?_, ?_, hz.blocked, ?_⟩
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hz.phase
      · simp only [List.length_cons, hz.card, hg]
        omega
      · exact fun a => Route.advance h.current hs (hz.join a)

/-- Use one ordinary shortest-gain call per nonempty block. -/
def solveFrom (seed : Selection n → Option (Selection n)) (find : Search n) (cap : ℕ) :
    ℕ → Selection n → List (Selection n) × Selection n
  | 0, s => ([], s)
  | f+1, s =>
    match seed s with
    | none => ([], s)
    | some t =>
      let block := loop find s (distance s t) cap t
      let rest := solveFrom seed find cap f block.2
      (t :: (block.1 ++ rest.1), rest.2)

theorem solveFrom_spec {seed : Selection n → Option (Selection n)}
    {find : Search n} (hseed : ∀ u, Independent A u → NextSpec A u (seed u))
    (hc : Complete A find) (hs : Independent A s)
    {fuel : ℕ} (hf : r < 2 * (s.card + fuel + 1)) :
    Route A s (solveFrom seed find (r/2+1) fuel s).1
      (solveFrom seed find (r/2+1) fuel s).2 := by
  induction fuel generalizing s with
  | zero => exact Route.halt hs ((optimal_iff_no_gain hs).1 (hs.saturated (by omega)))
  | succ f ih =>
    have hx := hseed s hs
    rw [solveFrom]
    cases he : seed s with
    | none =>
      rw [he] at hx
      exact Route.halt hs hx
    | some t =>
      rw [he] at hx
      change Shortest A s t at hx
      have h1 := (consecutive (Phase.openAt hs hx) hx.1 rfl).2.1
      have h2 := loop_spec hc h1 (fuel := r/2+1) (by omega)
      have h3 := ih h2.phase.current (by have := hx.1.2; have := h2.card; omega)
      exact Route.advance hs hx (h2.join h3)

variable [Fintype F] [DecidableEq F]

def test (A : PairMatrix F r n) (s t : Selection n) (d : ℕ) (u : Selection n) :=
  decide (distance t u = d) && decide (Disjoint (s ∆ t) (t ∆ u)) && decide (Gain A t u)

theorem test_iff : test A s t d u = true ↔ Eligible A s t d u := by
  simp [test, Eligible, and_assoc]

def findAll (A : PairMatrix F r n) : Search n :=
  fun s t d => (Reference.supports n).find? (test A s t d)

theorem findAll_complete (A : PairMatrix F r n) : Complete A (findAll A) := by
  intro s t k d _
  unfold findAll
  cases he : (Reference.supports n).find? (test A s t d) with
  | none =>
    exact fun u hu => List.find?_eq_none.mp he u (Reference.mem_supports _) (test_iff.2 hu)
  | some u => exact test_iff.mp (List.find?_some he)

def run (A : PairMatrix F r n) :=
  solveFrom (Reference.next A) (findAll A) (r/2+1) (r/2+1) ∅

def solve (A : PairMatrix F r n) := (run A).2

theorem route (A : PairMatrix F r n) : Route A ∅ (run A).1 (solve A) :=
  solveFrom_spec (fun u _ => Reference.next_spec A u) (findAll_complete A)
    (independent_empty A) (by omega)

theorem correct (A : PairMatrix F r n) : Optimal A (solve A) := (route A).optimal

theorem objective_eq (A : PairMatrix F r n) :
    (solve A).card = (Reference.solve A).card :=
  le_antisymm ((Reference.correct A).2 _ (correct A).1) ((correct A).2 _ (Reference.correct A).1)

end UMP.Batch
