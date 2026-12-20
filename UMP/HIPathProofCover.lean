import UMP.HIPathProofTrace
import UMP.HIInnerDummy

/-! # From paired paths to a matching on the full pivot footprint -/

namespace UMP.HI.Reverse

open Frozen Config Finset
variable {V F : Type} [Field F] [DecidableEq V]
  {A : V → V → F} {base : V → Bool} {x y : V} {U : Finset V}
  {ps : List (Pivot V)} {q : List V}

/-- Auxiliary invariant tracking the two endpoints of each nonzero entry. -/
def HasCover (A : V → V → F) (U : Finset V) : Prop :=
  ∃ M : Finset (V × V), Matches U M ∧
    ∀ e ∈ M, A e.1 e.2 ≠ 0 ∧ e.1 ∈ U ∧ e.2 ∈ U

theorem HasCover.add (m : HasCover A U) (nx : x ∉ U) (ny : y ∉ U)
    (ne : x ≠ y) (e : A x y ≠ 0) : HasCover A (insert x (insert y U)) := by
  obtain ⟨M,h,c⟩ := m
  have absent : (x,y) ∉ M := fun hz => nx (c _ hz).2.1
  refine ⟨insert (x,y) M,?_,?_⟩
  · intro z
    unfold degree
    rw [sum_insert absent]
    change _ + degree M z = _
    rw [h]
    by_cases zx : z = x
    · subst z; simp [hit,nx,ne]
    by_cases zy : z = y
    · subst z; simp [hit,ny,zx]
    simp [hit,zx,zy]
  · intro a ha
    rcases mem_insert.mp ha with rfl|old
    · exact ⟨e,by simp⟩
    obtain ⟨f,u,v⟩ := c a old
    exact ⟨f,by simp [u,v]⟩

theorem HasCover.pair (m : HasCover A U) (nx : x ∉ U) (ny : y ∉ U)
    (ne : x ≠ y) (e : Adj A x y) : HasCover A (insert x (insert y U)) := by
  rcases e with e|e
  · exact m.add nx ny ne e
  rw [insert_comm]
  exact m.add ny nx ne.symm e

theorem path_cover (h : Coupled A q) (nd : q.Nodup) : HasCover A q.toFinset := by
  induction h with
  | nil => exact ⟨∅,by simp [Matches,degree,hit],by simp⟩
  | cons e _ ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    rw [List.toFinset_cons,List.toFinset_cons]
    exact (ih nd.2.2).pair (by simpa using nd.1.2) (by simpa using nd.2.1) nd.1.1 e

omit [DecidableEq V] in
theorem cover_disjoint (p q : Pivot V) (apart : ∀ a b, endpoint p a ≠ endpoint q b) :
    tip p ≠ tip q ∧ tip p ≠ bud q ∧ bud p ≠ tip q ∧ bud p ≠ bud q := by
  have t (r : Pivot V) : tip r = endpoint r false := by
    cases h : r.tipRow <;> simp [tip,endpoint,h]
  have b (r : Pivot V) : bud r = endpoint r true := by
    cases h : r.tipRow <;> simp [bud,endpoint,h]
  rw [t,t,b,b]
  exact ⟨apart _ _,apart _ _,apart _ _,apart _ _⟩

theorem HasCover.extend (m : HasCover A U) (bi : Bipartite base A)
    (apart : ps.Pairwise (fun p q => ∀ a b, endpoint p a ≠ endpoint q b))
    (diag : ∀ p ∈ ps, A p.row p.col ≠ 0)
    (paired : ∀ p ∈ ps, tip p ∈ U ↔ bud p ∈ U) :
    ∃ W : Finset V, HasCover A W ∧
      ∀ z, z ∈ W ↔ z ∈ U ∨ ∃ p ∈ ps, z = tip p ∨ z = bud p := by
  induction ps with
  | nil => exact ⟨U,m,by simp⟩
  | cons p ps ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp apart
    have prior (q) (h : q ∈ ps) := List.mem_cons_of_mem p h
    obtain ⟨W,c,eq⟩ := ih tail (fun q h => diag q (prior q h))
      (fun q h => paired q (prior q h))
    have both := paired p List.mem_cons_self
    have desc (z : V) : (z ∈ U ∨ ∃ r ∈ p :: ps, z = tip r ∨ z = bud r) ↔
        z = tip p ∨ z = bud p ∨ z ∈ W := by
      rw [eq]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      rw [or_left_comm,or_assoc]
    by_cases present : tip p ∈ U
    · have pt := (eq _).mpr (.inl present)
      have pb := (eq _).mpr (.inl (both.mp present))
      refine ⟨W,c,fun z => ?_⟩
      rw [desc]
      exact ⟨fun h => .inr (.inr h),fun h => by rcases h with rfl|rfl|h <;> assumption⟩
    have nt : tip p ∉ W := by
      intro ht
      obtain ⟨q,hq,he⟩ := ((eq _).mp ht).resolve_left present
      have a := cover_disjoint p q (dis q hq)
      exact he.elim a.1 a.2.1
    have nb : bud p ∉ W := by
      intro hb
      obtain ⟨q,hq,he⟩ := ((eq _).mp hb).resolve_left (mt both.mpr present)
      have a := cover_disjoint p q (dis q hq)
      exact he.elim a.2.2.1 a.2.2.2
    have e := diagonal_edge (p := p) (diag p List.mem_cons_self)
    exact ⟨_,c.pair nt nb (fun h => bi.flip e (congrArg base h)) e,
      fun z => by rw [desc,mem_insert,mem_insert]⟩

end UMP.HI.Reverse
