import UMP.HIInnerPair

/-! # Reverse insertion order suffices to peel any omitted dummy pairs -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] [DecidableEq F] [DecidableEq V]
  {A : V → V → F} {base : V → Bool} {x y : V} {D U : Finset V}
  {p q : Pivot V} {ps : List (Pivot V)}

omit [DecidableEq F] [DecidableEq V] in
theorem diagonal_of_reverse (r : Pivot.Reverse A ps) (m : p ∈ ps) :
    A p.row p.col ≠ 0 := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact r.1
    · exact ih r.2.2 h

/-- Each discarded tip must avoid U. No condition on the discarded buds
is needed. The protected order handles edges between discarded pairs. -/
theorem peel_omitted (bi : Bipartite base A) (r : Pivot.Reverse A ps)
    (incl : U ⊆ D) (both : ∀ p ∈ ps, tip p ∈ D ∧ bud p ∈ D)
    (cover : ∀ z ∈ D, z ∈ U ∨ ∃ p ∈ ps, z = tip p ∨ z = bud p)
    (split : ∀ p ∈ ps, (tip p ∈ U ∧ bud p ∈ U) ∨ ∀ z ∈ U, ¬ Adj A (tip p) z)
    (empty : rest (pattern A) U U = ∅) : rest (pattern A) D D = ∅ := by
  induction ps generalizing U with
  | nil =>
    have back : D ⊆ U := by intro z hz; simpa using cover z hz
    rw [Subset.antisymm incl back] at empty
    exact empty
  | cons p ps ih =>
    have prior (q) (m : q ∈ ps) := List.mem_cons_of_mem p m
    have keep (q) (m : q ∈ ps) := both _ (prior q m)
    rcases split p List.mem_cons_self with ⟨a,b⟩|quiet
    · refine ih r.2.2 incl keep ?_ (fun q m => split _ (prior q m)) empty
      intro z hz
      rcases cover z hz with h|⟨q,m,e⟩
      · exact .inl h
      rcases List.mem_cons.mp m with rfl|g
      · exact .inl (e.elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b))
      · exact .inr ⟨q,g,e⟩
    obtain ⟨a,b⟩ := both p List.mem_cons_self
    refine ih r.2.2 (insert_subset a (insert_subset b incl)) keep ?_ ?_
      (peel_pair bi (diagonal_edge r.1) quiet empty)
    · intro z hz
      rcases cover z hz with h|⟨q,m,e⟩
      · exact .inl (mem_insert_of_mem (mem_insert_of_mem h))
      rcases List.mem_cons.mp m with rfl|g
      · left
        simp only [mem_insert]
        exact e.imp_right Or.inl
      · exact .inr ⟨q,g,e⟩
    · intro q m
      rcases split _ (prior q m) with ⟨t,b⟩|h
      · exact .inl ⟨mem_insert_of_mem (mem_insert_of_mem t),
          mem_insert_of_mem (mem_insert_of_mem b)⟩
      right
      have no := avoids_endpoints bi r.1 (diagonal_of_reverse r.2.2 m) (r.2.1 _ m)
      intro z hz
      rw [mem_insert,mem_insert] at hz
      rcases hz with rfl|rfl|m'
      · exact no.1
      · exact no.2
      · exact h _ m'

end UMP.HI.Reverse
