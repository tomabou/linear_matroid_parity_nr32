import UMP.StoredSweep
import UMP.DictionaryThreePhase

/-!
# A numerical independence test over any field with decidable equality

Run the singleton-row sweep on exactly the selected labels. All those
labels are accepted precisely when their original columns are independent.
No coefficient vectors are enumerated. The same sweep invariant gives the
two-phase numerical search specification over infinite fields as well.
-/

namespace UMP

open Finset Augment Dictionary

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A M : PairMatrix F r n}
  {s t : Selection n} {Z : Finset (Fin r)}

namespace UnitPhase

/-- Accounting for an arbitrary list of offers. The supplied upper set t
contains the starting selection and all offers. -/
theorem pivots_prefix (xs : List (Fin n)) {h : Completed A s Z} (v : Valid h M)
    (sub : s ⊆ t) (offers : ∀ x ∈ xs, x ∈ t) :
    let z := pivots xs s Z M
    Prefix A s xs z.path z.chosen ∧ z.chosen ⊆ t ∧
      ∃ g : Completed A z.chosen z.active, Valid g z.table := by
  induction xs generalizing s Z M with
  | nil =>
    exact ⟨⟨Subset.rfl,h.independent,by simp,rfl,fun a => a⟩,sub,h,v⟩
  | cons i xs ih =>
    have tail : ∀ x ∈ xs, x ∈ t := fun x hx => offers x (List.mem_cons_of_mem _ hx)
    have skip (u : Unavailable A s i) :
        let z := pivots xs s Z M
        Prefix A s (i :: xs) z.path z.chosen ∧ z.chosen ⊆ t ∧
          ∃ g : Completed A z.chosen z.active, Valid g z.table := by
      obtain ⟨a,more⟩ := ih v sub tail
      refine ⟨⟨a.grows,a.feasible,?_,a.count,a.join⟩,more⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact u.later a.grows
      · exact a.rejected j hm
    dsimp only
    rw [pivots]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact skip (.inl hi)
    rw [ite_eq_right hi]
    have hp := findPivot_spec v hi
    cases he : findPivot M Z i with
    | none =>
      rw [he] at hp
      exact skip (.inr hp)
    | some p =>
      obtain ⟨x,y⟩ := p
      rw [he] at hp
      obtain ⟨step,nz⟩ := hp
      have hi' : insert i s ⊆ t := insert_subset_iff.mpr ⟨offers i List.mem_cons_self,sub⟩
      obtain ⟨a,more⟩ := ih (update_valid v nz step.next) hi' tail
      simp only [store_eq]
      refine ⟨⟨(subset_insert _ _).trans a.grows,a.feasible,?_,?_,?_⟩,more⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · exact Or.inl (a.grows (mem_insert_self _ _))
        · exact a.rejected j hm
      · simp only [a.count,card_insert_of_notMem hi,List.length_cons]
        omega
      · exact fun p => Route.advance h.independent (accepted hi step.gain.1).1 (a.join p)

theorem numerical_prefix (A : PairMatrix F r n) :
    let z := numerical A
    Prefix A ∅ (List.finRange n) z.path z.chosen ∧
      ∃ g : Completed A z.chosen z.active, Valid g z.table := by
  obtain ⟨p,_,g,v⟩ := pivots_prefix (List.finRange n) (start_valid A)
    (t := univ) (empty_subset _) (fun _ _ => mem_univ _)
  exact ⟨p,g,v⟩

end UnitPhase

/-- Only the offered pair labels and the current numerical table are used. -/
def rankTest (A : PairMatrix F r n) (s : Selection n) : Bool :=
  decide ((Stored.sweep (s.sort (· ≤ ·)) ∅ univ (Stored.build A)).chosen = s)

theorem rankTest_iff : rankTest A s = true ↔ Independent A s := by
  obtain ⟨p,sub,_⟩ := UnitPhase.pivots_prefix (s.sort (· ≤ ·))
    (UnitPhase.start_valid A) (empty_subset s) (by simp)
  rw [rankTest,decide_eq_true_eq,Stored.sweep_eq,Stored.read_build]
  constructor
  · intro eq
    exact eq ▸ p.feasible
  · intro hi
    refine Subset.antisymm sub (fun i hm => ?_)
    exact (p.rejected i (by simpa using hm)).resolve_right
      (fun bad => bad (hi.subset (insert_subset_iff.mpr ⟨hm,sub⟩)))

namespace Dictionary.Three

open Panels.Exec

/-- The length-one and length-three numerical phases do not require
a finite enumeration of the field. -/
theorem numerical_spec_field (A : PairMatrix F r n) :
    Independent A (numerical A).2 ∧
    (∀ t, Gain A (numerical A).2 t → 5 ≤ distance (numerical A).2 t) ∧
    (∀ {l u}, Route A (numerical A).2 l u → Route A ∅ ((numerical A).1 ++ l) u) := by
  obtain ⟨prefixRun,h,_⟩ := UnitPhase.numerical_prefix A
  have b : Blocked A (UnitPhase.numerical A).chosen :=
    fun i hi => (prefixRun.rejected i (List.mem_finRange i)).resolve_left hi
  have done := loop_spec h b (fuel := r/2+1) (by omega)
  unfold numerical
  simp only [input_eq,restoreOrdered_spec (initial A) h (subset_univ _)]
  refine ⟨done.feasible,done.lower,?_⟩
  intro l u route
  rw [List.append_assoc]
  exact prefixRun.join (done.join route)

end Dictionary.Three
end UMP
