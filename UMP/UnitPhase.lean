import UMP.Batch

/-!
# Length-one phase (Section 1.6)

Each label gets a single opportunity, since a failed insertion cannot
become possible as long as only successful insertions intervene.
-/

namespace UMP.UnitPhase
open Finset

variable {F : Type} [Field F] {r n : ℕ}
  {A : PairMatrix F r n} {s t : Selection n} {i : Fin n}

theorem unit_iff (h : Gain A s t) :
    distance s t = 1 ↔ ∃ i ∉ s, insert i s = t := by
  rw [h.length, exists_eq_insert_iff]
  have hc := h.2.symm
  rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
  omega

theorem accepted (hi : i ∉ s) (ht : Independent A (insert i s)) :
    Shortest A s (insert i s) ∧ distance s (insert i s) = 1 := by
  have g : Gain A s (insert i s) := ⟨ht, card_insert_of_notMem hi⟩
  have h := (unit_iff g).2 ⟨i, hi, rfl⟩
  refine ⟨⟨g, ?_⟩, h⟩
  intro u hu
  rw [h, hu.length]
  omega

def Unavailable (A : PairMatrix F r n) (s : Selection n) (i : Fin n) :=
  i ∈ s ∨ ¬ Independent A (insert i s)

theorem Unavailable.later (h : Unavailable A s i) (hst : s ⊆ t) : Unavailable A t i :=
  h.imp (fun hi => hst hi) (fun hn ht => hn (ht.subset (insert_subset_insert i hst)))

structure Prefix (A : PairMatrix F r n) (s : Selection n)
    (order : List (Fin n)) (l : List (Selection n)) (t : Selection n) : Prop where
  grows : s ⊆ t
  feasible : Independent A t
  rejected : ∀ i ∈ order, Unavailable A t i
  count : t.card = s.card + l.length
  join : ∀ {z rest}, Route A t rest z → Route A s (l ++ rest) z

variable [Fintype F] [DecidableEq F]

def canAdd (A : PairMatrix F r n) (s : Selection n) (i : Fin n) : Bool :=
  letI := Reference.decideIndependent A (insert i s)
  decide (i ∉ s ∧ Independent A (insert i s))

theorem canAdd_iff : canAdd A s i = true ↔ i ∉ s ∧ Independent A (insert i s) :=
  by simp [canAdd]

def sweep (A : PairMatrix F r n) :
    List (Fin n) → Selection n → List (Selection n) × Selection n
  | [], s => ([], s)
  | i :: is, s =>
    if canAdd A s i then
      let t := insert i s
      let tail := sweep A is t
      (t :: tail.1, tail.2)
    else sweep A is s

theorem sweep_spec (order : List (Fin n)) (hs : Independent A s) :
    Prefix A s order (sweep A order s).1 (sweep A order s).2 := by
  induction order generalizing s with
  | nil => exact ⟨Subset.rfl, hs, by simp, rfl, fun e => e⟩
  | cons i is ih =>
    rw [sweep]
    split
    · next h =>
        obtain ⟨hi,ht⟩ := canAdd_iff.mp h
        have haux := ih ht
        refine ⟨(subset_insert _ _).trans haux.grows, haux.feasible, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with e|e
          · subst x; exact Or.inl (haux.grows (mem_insert_self _ _))
          · exact haux.rejected x e
        · simp only [haux.count, List.length_cons, card_insert_of_notMem hi]
          omega
        · exact fun a => Route.advance hs (accepted hi ht).1 (haux.join a)
    · next h =>
        have haux := ih hs
        refine ⟨haux.grows, haux.feasible, ?_, haux.count, haux.join⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · subst x
          have hbad : Unavailable A s i := by
            by_cases hi : i ∈ s
            · exact Or.inl hi
            · exact Or.inr (fun ht => h (canAdd_iff.mpr ⟨hi,ht⟩))
          exact hbad.later haux.grows
        · exact haux.rejected x e

def first (A : PairMatrix F r n) := sweep A (List.finRange n) ∅

theorem blocked (A : PairMatrix F r n) (g : Gain A (first A).2 t) :
    3 ≤ distance (first A).2 t := by
  by_contra! h
  have hd := g.length
  obtain ⟨i,hi,rfl⟩ := (unit_iff g).1 (by omega)
  have hx := sweep_spec (List.finRange n) (independent_empty A)
  exact (hx.rejected i (by simp)).resolve_left hi g.1

/-- First the one-pass unit phase, then the general blocking search. -/
def run (A : PairMatrix F r n) :=
  let x := first A
  let y := Batch.solveFrom (Reference.next A) (Batch.findAll A) (r/2+1) (r/2+1) x.2
  (x.1 ++ y.1, y.2)

theorem route (A : PairMatrix F r n) : Route A ∅ (run A).1 (run A).2 := by
  have hx := sweep_spec (List.finRange n) (independent_empty A)
  exact hx.join (Batch.solveFrom_spec (fun u _ => Reference.next_spec A u)
    (Batch.findAll_complete A) hx.feasible (by omega))

theorem correct (A : PairMatrix F r n) : Optimal A (run A).2 := (route A).optimal

end UMP.UnitPhase
