import UMP.HIDirtyCore

/-! # Peeling a tip with no contact to the retained vertices -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] [DecidableEq F] [DecidableEq V]
  {A : V → V → F} {base : V → Bool} {x y : V} {D U : Finset V}
  {p q : Pivot V} {ps : List (Pivot V)}

omit [DecidableEq F] [DecidableEq V] in
theorem diagonal_edge (d : A p.row p.col ≠ 0) : Adj A (tip p) (bud p) := by
  cases e : p.tipRow <;> simp [tip,bud,e,Adj,d]

omit [DecidableEq F] [DecidableEq V] in
theorem avoids_endpoints (bi : Bipartite base A) (d : A p.row p.col ≠ 0)
    (e : A q.row q.col ≠ 0) (avoid : q.Avoids A p) :
    ¬ Adj A (tip q) (tip p) ∧ ¬ Adj A (tip q) (bud p) := by
  obtain ⟨pr,pc⟩ := bi _ _ d
  obtain ⟨qr,qc⟩ := bi _ _ e
  have no : ¬ Adj A (tip q) p.row ∧ ¬ Adj A (tip q) p.col := by
    cases b : q.tipRow
    · simp only [Pivot.Avoids,b,Bool.false_eq_true,ite_false] at avoid
      simp only [tip,b,Bool.false_eq_true,ite_false]
      exact ⟨fun h => ((bi.col qc).mp h) avoid,fun h => bi.flip h (qc.trans pc.symm)⟩
    · simp only [Pivot.Avoids,b,ite_true] at avoid
      simp only [tip,b,ite_true]
      exact ⟨fun h => bi.flip h (qr.trans pr.symm),fun h => ((bi.row qr).mp h) avoid⟩
  cases b : p.tipRow
  · simpa [tip,bud,b] using And.intro no.2 no.1
  · simpa [tip,bud,b] using no

/-- The bud can still have arbitrary contacts with retained vertices. -/
theorem peel_pair (bi : Bipartite base A) (edge : Adj A x y)
    (quiet : ∀ z ∈ U, ¬ Adj A x z) (empty : rest (pattern A) U U = ∅) :
    rest (pattern A) (insert x (insert y U)) (insert x (insert y U)) = ∅ := by
  let W := insert x (insert y U)
  let S := rest (pattern A) W W
  obtain ⟨sub,closed,_⟩ := rest_spec (pattern A) W W
  have mx : x ∈ W := mem_insert_self _ _
  have my : y ∈ W := mem_insert_of_mem (mem_insert_self _ _)
  have bys : y ∉ S := by
    intro m
    obtain ⟨z,h,ne,e⟩ := closed _ m _ mx (pattern_iff.mpr edge)
    have a := pattern_iff.mp e
    rcases mem_insert.mp (sub h) with rfl|hz
    · exact bi.flip a rfl
    · exact quiet z ((mem_insert.mp hz).resolve_left ne) a
  have unique (z) (hz : z ∈ S) : z = x ∨ z ∈ U :=
    (mem_insert.mp (sub hz)).imp_right fun h =>
      (mem_insert.mp h).resolve_left fun (eq : z = y) => bys (eq ▸ hz)
  have core : S ∩ U ⊆ rest (pattern A) U U := by
    apply (rest_spec _ _ _).2.2 _ inter_subset_right
    intro v mv z mz e
    obtain ⟨w,h,n,a⟩ := closed _ (mem_inter.mp mv).1 _
      (mem_insert_of_mem (mem_insert_of_mem mz)) e
    have mem := (unique w h).resolve_left fun eq => quiet z mz (eq ▸ (pattern_iff.mp a).symm)
    exact ⟨w,mem_inter.mpr ⟨h,mem⟩,n,a⟩
  rw [empty] at core
  have only (z) (hz : z ∈ S) := (unique z hz).resolve_right fun h =>
    notMem_empty _ (core (mem_inter.mpr ⟨hz,h⟩))
  apply subset_empty.mp
  intro z hz
  obtain ⟨w,h,n,_⟩ := closed x (only z hz ▸ hz) _ my (pattern_iff.mpr edge.symm)
  exact (n (only w h)).elim

end UMP.HI.Reverse
