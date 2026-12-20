import UMP.UnitPhase

/-!
# Greedy decisions over an arbitrary field

`Greedy A s xs t` records the decisions of a left-to-right pass as a
proposition. The program implements each decision by a numerical pivot.
The proof uses no decision procedure for linear independence. When the
field is finite, `Greedy.eq_sweep` also identifies the result of the
exhaustive reference implementation.
-/

namespace UMP.UnitBatch
open Finset UnitPhase

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
  {s t : Selection n} {xs : List (Fin n)}

/-- A rejected offer is unavailable at that point. An accepted offer
inserts a fresh label and preserves independence. -/
inductive Greedy (A : PairMatrix F r n) :
    Selection n → List (Fin n) → Selection n → Prop
  | nil (s : Selection n) : Greedy A s [] s
  | skip {s t : Selection n} {i : Fin n} {xs : List (Fin n)} :
      Unavailable A s i → Greedy A s xs t → Greedy A s (i :: xs) t
  | take {s t : Selection n} {i : Fin n} {xs : List (Fin n)} :
      i ∉ s → Independent A (insert i s) → Greedy A (insert i s) xs t → Greedy A s (i :: xs) t

/-- The accepted selections witness a prefix of shortest gains. All
rejections persist, so every offered label is unavailable at the end. -/
theorem Greedy.prefix (g : Greedy A s xs t) (hs : Independent A s) :
    ∃ l, Prefix A s xs l t := by
  induction g with
  | nil => exact ⟨[],Subset.rfl,hs,by simp,rfl,fun h => h⟩
  | @skip s t i xs no _ ih =>
    obtain ⟨l,p⟩ := ih hs
    refine ⟨l,p.grows,p.feasible,?_,p.count,p.join⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact no.later p.grows
    · exact p.rejected j h
  | @take s t i xs fresh ok _ ih =>
    obtain ⟨l,p⟩ := ih ok
    refine ⟨insert i s :: l,(subset_insert _ _).trans p.grows,p.feasible,?_,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact Or.inl (p.grows (mem_insert_self _ _))
      · exact p.rejected j h
    · simp only [p.count,card_insert_of_notMem fresh,List.length_cons]
      omega
    · exact fun h => Route.advance hs (accepted fresh ok).1 (p.join h)

/-- The finite-field exhaustive sweep is needed only for this comparison. -/
theorem Greedy.eq_sweep [Fintype F] [DecidableEq F] (g : Greedy A s xs t) :
    t = (sweep A xs s).2 := by
  induction g with
  | nil => rfl
  | @skip s t i xs no _ ih =>
    have h : canAdd A s i ≠ true := by
      intro h
      obtain ⟨fresh,ok⟩ := canAdd_iff.mp h
      exact no.elim fresh (fun bad => bad ok)
    rw [sweep,ite_eq_right h]
    exact ih
  | take fresh ok _ ih =>
    rw [sweep,ite_eq_left (canAdd_iff.mpr ⟨fresh,ok⟩)]
    exact ih

theorem Greedy.eq_first [Fintype F] [DecidableEq F]
    (g : Greedy A ∅ (List.finRange n) t) : t = (first A).2 :=
  g.eq_sweep

end UMP.UnitBatch
