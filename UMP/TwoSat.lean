import UMP.TwoSatReach

/-!
# Deterministic binary clause solver

Process variables in clause order. Test whether the current decisions
together with the positive literal have a consistent implication closure.
If so, overwrite any existing satisfying assignment on that closure.
Otherwise every extending solution must choose false for this variable.
This preserves existence of a solution, even if variables occur many times.
A final verification against the supplied clauses gives both directions.

The solver stores reached literals explicitly and makes no recursive
branching decisions. Only decidable equality on labels is required.
-/

namespace UMP.TwoSat

open Finset

variable {V : Type} [DecidableEq V]
variable {s t : Finset (Lit V)} {C : List (Clause V)} {f : V → Bool}

instance (C : List (Clause V)) (f : V → Bool) : Decidable (Sat C f) := by
  unfold Sat Holds
  infer_instance

instance (s : Finset (Lit V)) : Decidable (Clean s) := by
  unfold Clean
  infer_instance

def overwrite (t : Finset (Lit V)) (f : V → Bool) (x : V) : Bool :=
  if (x,true) ∈ t then true else if (x,false) ∈ t then false else f x

theorem overwrite_agrees (ht : Clean t) (f : V → Bool) : Agrees (overwrite t f) t := by
  rintro ⟨x,b⟩ h
  have hn := ht _ h
  cases b <;> simp [flip] at hn <;> simp [overwrite,h,hn]

theorem overwrite_change {a : Lit V} (h : f a.1 = a.2)
    (hne : overwrite t f a.1 ≠ a.2) : flip a ∈ t := by
  rcases a with ⟨x,b⟩
  change f x = b at h
  change overwrite t f x ≠ b at hne
  cases b
  · by_contra hn
    change (x,true) ∉ t at hn
    simp [overwrite,h,hn] at hne
  · by_contra hn
    change (x,false) ∉ t at hn
    simp [overwrite,h,hn] at hne

theorem overwrite_sat (hc : Closed C t) (ht : Clean t) (hf : Sat C f) :
    Sat C (overwrite t f) := by
  have hn := overwrite_agrees ht f
  intro c h
  rcases hf c h with hx|hy
  · by_cases hx' : overwrite t f c.1.1 = c.1.2
    · exact .inl hx'
    · exact .inr (hn _ ((hc _ h).1 (overwrite_change hx hx')))
  · by_cases hy' : overwrite t f c.2.1 = c.2.2
    · exact .inr hy'
    · exact .inl (hn _ ((hc _ h).2 (overwrite_change hy hy')))

def Possible (C : List (Clause V)) (s : Finset (Lit V)) : Prop :=
  ∃ f, Sat C f ∧ Agrees f s

/-- One attempt, with the number of propagation sweeps performed. -/
def attempt (C : List (Clause V)) (fuel : ℕ) (x : V) (s : Finset (Lit V)) :
    Finset (Lit V) × ℕ :=
  let t := flood C fuel (insert (x,true) s)
  let answer := decide (Clean t.1)
  (insert (x,answer) s, t.2)

theorem attempt_spec (h : Possible C s) (x : V) :
    Possible C (attempt C (pool C).card x s).1 := by
  obtain ⟨f,hf,ha⟩ := h
  let t := (flood C (pool C).card (insert (x,true) s)).1
  obtain ⟨hsub,hcl,he,_⟩ := flood_spec (pool C).card (s := insert (x,true) s)
    (card_le_card sdiff_subset)
  change Possible C (insert (x,decide (Clean t)) s)
  by_cases ht : Clean t
  · rw [decide_eq_true ht]
    exact ⟨overwrite t f,overwrite_sat hcl ht hf,
      fun a h => overwrite_agrees ht f a (hsub h)⟩
  · rw [decide_eq_false ht]
    have hn : f x ≠ true := by
      intro hx
      apply ht
      apply (he f hf _).clean
      intro a h
      rcases mem_insert.mp h with rfl | hs
      · exact hx
      · exact ha _ hs
    refine ⟨f,hf,?_⟩
    intro a h
    rcases mem_insert.mp h with rfl | hs
    · exact Bool.eq_false_iff.mpr hn
    · exact ha _ hs

def search (C : List (Clause V)) (fuel : ℕ) :
    List V → Finset (Lit V) → Finset (Lit V) × ℕ
  | [], s => (s,0)
  | x :: xs, s =>
    let p := attempt C fuel x s
    let y := search C fuel xs p.1
    (y.1,p.2+y.2)

theorem search_possible (h : Possible C s) (xs : List V) :
    Possible C (search C (pool C).card xs s).1 := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (attempt_spec h x)

theorem search_marks (C : List (Clause V)) (fuel : ℕ) (xs : List V) (s : Finset (Lit V)) :
    let y := search C fuel xs s
    s ⊆ y.1 ∧ ∀ x ∈ xs, ∃ b : Bool, (x,b) ∈ y.1 := by
  induction xs generalizing s with
  | nil => exact ⟨Subset.rfl,fun x hx => by contradiction⟩
  | cons x xs ih =>
    obtain ⟨hsub,hval⟩ := ih (attempt C fuel x s).1
    refine ⟨(subset_insert _ _).trans hsub, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨_,hsub (mem_insert_self _ _)⟩
    · exact hval _ h

def labels (C : List (Clause V)) : List V :=
  ((C.map fun c => c.1.1) ++ (C.map fun c => c.2.1)).dedup

def run (C : List (Clause V)) := search C (pool C).card (labels C) ∅

def candidate (C : List (Clause V)) : V → Bool :=
  let s := (run C).1
  fun x => decide ((x,true) ∈ s)

theorem candidate_complete (h : Sat C f) : Sat C (candidate C) := by
  obtain ⟨g,hg,ha⟩ := search_possible (s := ∅)
    (show Possible C ∅ from ⟨f,h,by intro _ hx; simp at hx⟩) (labels C)
  have eq (x : V) (hx : x ∈ labels C) : candidate C x = g x := by
    obtain ⟨b,hb⟩ := (search_marks C (pool C).card (labels C) ∅).2 x hx
    have hgb : g x = b := ha _ hb
    have both : (x,true) ∈ (run C).1 ↔ g x = true := by
      refine ⟨fun hm => ha _ hm,fun hm => ?_⟩
      have : b = true := hgb.symm.trans hm
      rw [this] at hb
      exact hb
    exact Bool.eq_iff_iff.mpr (by simp only [candidate, decide_eq_true_iff, both])
  intro c hc
  have h1 : c.1.1 ∈ labels C :=
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map_of_mem hc))
  have h2 : c.2.1 ∈ labels C :=
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem hc))
  unfold Holds
  rw [eq _ h1,eq _ h2]
  exact hg c hc

def solve (C : List (Clause V)) : Option (V → Bool) :=
  let f := candidate C
  if Sat C f then some f else none

theorem solve_spec (C : List (Clause V)) :
    match solve C with
    | some f => Sat C f
    | none => ∀ f, ¬Sat C f := by
  unfold solve
  dsimp only
  by_cases h : Sat C (candidate C)
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact fun _ hf => h (candidate_complete hf)

end UMP.TwoSat
