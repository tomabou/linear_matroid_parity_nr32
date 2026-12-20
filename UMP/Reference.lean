import UMP.Run

/-!
# A deterministic, exhaustive reference implementation

The executable loop is useful as a correctness benchmark for refinements.
The list of candidate supports alone has exponential length.
-/

namespace UMP.Reference

variable {F : Type} [Field F] {r n : ℕ}

/-- All supports in a deterministic order, before filtering. -/
def supports (n : ℕ) : List (Selection n) :=
  (List.finRange n).sublists.map List.toFinset

theorem supports_length (n : ℕ) : (supports n).length = 2 ^ n := by
  simp [supports, List.length_sublists]

theorem mem_supports (s : Selection n) : s ∈ supports n := by
  refine List.mem_map.mpr ⟨(List.finRange n).filter (· ∈ s), ?_, ?_⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · ext i
    simp

variable [Fintype F] [DecidableEq F]

/-- Direct finite decision procedure for column independence. -/
def decideIndependent (A : PairMatrix F r n) (s : Selection n) : Decidable (Independent A s) :=
  decidable_of_iff _ (Fintype.linearIndependent_iff (R := F) (v := columns A s)).symm

instance decideGain (A : PairMatrix F r n) (s t : Selection n) : Decidable (Gain A s t) := by
  letI := decideIndependent A t
  unfold Gain
  infer_instance

variable (A : PairMatrix F r n) (s : Selection n)

/-- Scan the list, retaining a minimum-distance gain. Ties prefer earlier entries. -/
def scan : List (Selection n) → Option (Selection n)
  | [] => none
  | u :: us =>
    let other := scan us
    if Gain A s u then
      match other with
      | none => some u
      | some v => if distance s u ≤ distance s v then some u else some v
    else other

def Spec (xs : List (Selection n)) : Option (Selection n) → Prop
  | none => ∀ u ∈ xs, ¬Gain A s u
  | some v => Gain A s v ∧ v ∈ xs ∧
      ∀ u ∈ xs, Gain A s u → distance s v ≤ distance s u

theorem scan_spec (xs : List (Selection n)) : Spec A s xs (scan A s xs) := by
  induction xs with
  | nil => simp [scan, Spec]
  | cons u us ih =>
    simp only [scan]
    by_cases hu : Gain A s u
    · rw [ite_eq_left hu]
      cases hv : scan A s us with
      | none =>
        rw [hv] at ih
        simp only [Spec] at ih ⊢
        refine ⟨hu, List.mem_cons_self, ?_⟩
        intro z hz hg
        rcases List.mem_cons.mp hz with e|e
        · subst z; exact le_rfl
        · exact False.elim (ih z e hg)
      | some v =>
        rw [hv] at ih
        simp only [Spec] at ih
        dsimp only
        by_cases hc : distance s u ≤ distance s v
        · rw [ite_eq_left hc]
          refine ⟨hu, List.mem_cons_self, ?_⟩
          intro z hz hg
          rcases List.mem_cons.mp hz with e|e
          · subst z; exact le_rfl
          · exact hc.trans (ih.2.2 z e hg)
        · rw [ite_eq_right hc]
          refine ⟨ih.1, List.mem_cons_of_mem _ ih.2.1, ?_⟩
          intro z hz hg
          rcases List.mem_cons.mp hz with e|e
          · subst z; exact le_of_not_ge hc
          · exact ih.2.2 z e hg
    · rw [ite_eq_right hu]
      cases hv : scan A s us with
      | none =>
        rw [hv] at ih
        simp [Spec, hu]
        exact ih
      | some v =>
        rw [hv] at ih
        simp only [Spec] at ih
        refine ⟨ih.1, List.mem_cons_of_mem _ ih.2.1, ?_⟩
        intro z hz hg
        rcases List.mem_cons.mp hz with e|e
        · exact False.elim (hu (e ▸ hg))
        · exact ih.2.2 z e hg

def next (s : Selection n) : Option (Selection n) := scan A s (supports n)

theorem next_spec (s : Selection n) : NextSpec A s (next A s) := by
  have h := scan_spec A s (supports n)
  unfold next
  cases he : scan A s (supports n) with
  | none =>
    rw [he] at h
    rintro ⟨t, ht⟩
    exact h t (mem_supports _) ht
  | some t =>
    rw [he] at h
    simp only [Spec] at h
    exact ⟨h.1, fun u hu => h.2.2 u (mem_supports _) hu⟩

def run := drive (next A) (r / 2 + 1) ∅

def solve : Selection n := (run A).2

theorem route : Route A ∅ (run A).1 (solve A) :=
  drive_start _ (fun u _ => next_spec A u)

theorem correct : Optimal A (solve A) := (route A).optimal

theorem count : (run A).1.length = (solve A).card := by
  simpa using (route A).length.symm

end UMP.Reference
