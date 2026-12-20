import UMP.HIInnerPath

/-! # Every subfamily of HI dummy pairs peels on its own -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] [DecidableEq F] [DecidableEq V]
  {A : V → V → F} {base : V → Bool} {x y : V} {D U : Finset V}
  {p q : Pivot V} {ps : List (Pivot V)}

variable {t : State V F} {M : V → V → F} {O : Set V}

omit [Field F] [DecidableEq F] [DecidableEq V] in
theorem names_pair (p : Pivot V) : Model.Frame.Named p = (tip p,bud p) := by
  cases e : p.tipRow <;> simp [Model.Frame.Named,tip,bud,e]

theorem Log.dummy_rest (log : Log O M t ps) (bi : Bipartite base t.A)
    (both : ∀ e ∈ t.dummy, e.1 ∈ D ↔ e.2 ∈ D)
    (only : ∀ z ∈ D, OnDummy t z) :
    rest (pattern t.A) D D = ∅ := by
  let keep (p : Pivot V) := decide (tip p ∈ D)
  apply peel_omitted bi (log.built.reverse.filtered keep) (empty_subset D)
  · intro p m
    obtain ⟨mp,g⟩ := List.mem_filter.mp m
    have h : tip p ∈ D := of_decide_eq_true g
    have e : (tip p,bud p) ∈ t.dummy := by
      rw [log.stored]
      exact mem_pairs.mpr ⟨_,mp,names_pair _⟩
    exact ⟨h,(both _ e).mp h⟩
  · intro z hz
    obtain ⟨e,m,v⟩ := only z hz
    have paired := both _ m
    rw [log.stored] at m
    obtain ⟨p,mp,eq⟩ := mem_pairs.mp m
    rw [names_pair] at eq
    subst e
    refine .inr ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true ?_⟩,v⟩
    rcases v with rfl|rfl
    · exact hz
    · exact paired.mpr hz
  · simp
  · exact subset_empty.mp (rest_spec _ _ _).1

end UMP.HI.Reverse

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Peel Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_dummy_rest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (D : Finset (Vertex n r (N+1))) (both : ∀ e ∈ t.dummy, e.1 ∈ D ↔ e.2 ∈ D)
    (only : ∀ z ∈ D, OnDummy t z) :
    rest (pattern t.A) D D = ∅ := by
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  exact log.dummy_rest (outer_data hs bound hit).core.bi both only

theorem hit_dummy_independent (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Frozen.Selection (Vertex n r (N+1)) ι)
    (cols : ∀ i, (setup s (Blocks.active A s) N).base (L.col i) = false)
    (both : ∀ e ∈ t.dummy, e.1 ∈ L.vertices ↔ e.2 ∈ L.vertices)
    (only : ∀ z ∈ L.vertices, OnDummy t z) :
    (L.minor t.A).det ≠ 0 :=
  minor_of_support (outer_data hs bound hit).core.bi L cols
    (hit_dummy_rest hs bound hit _ both only)

end UMP.HI.Reverse
