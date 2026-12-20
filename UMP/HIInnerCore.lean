import UMP.HIInnerDummy

/-! # Any obstruction on the retained blocks reaches a non-dummy path vertex -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Peel Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem pathBlocks_pair (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (e) (m : e ∈ t.dummy) : e.1 ∈ pathBlocks t x y ↔ e.2 ∈ pathBlocks t x y := by
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have same : t.block e.1 = t.block e.2 := by
    rw [log.stored] at m
    obtain ⟨p,mp,eq⟩ := mem_pairs.mp m
    rw [names_pair] at eq
    subst e
    exact log.confined p mp _ (diagonal_edge (diagonal_of_reverse log.built.reverse mp))
  exact ⟨fun h => pathBlocks_same h same.symm
    ((mem_footprint _).mpr (.inr ⟨_,m,.inr rfl⟩)),fun h =>
    pathBlocks_same h same ((mem_footprint _).mpr (.inr ⟨_,m,.inl rfl⟩))⟩

theorem closed_reaches_path (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {S : Finset (Vertex n r (N+1))} (sub : S ⊆ pathBlocks t x y) (non : S.Nonempty)
    (closed : Closed (pattern t.A) (pathBlocks t x y) S) :
    (∃ z ∈ S, z ∈ t.path x ++ t.path y ∧ ¬ OnDummy t z) ∧
      ∃ w ∈ S, w ∉ portals t x y := by
  constructor
  · by_contra! all
    let D := (pathBlocks t x y).filter fun z =>
      ∃ e ∈ t.dummy, z = e.1 ∨ z = e.2
    have both (e) (m : e ∈ t.dummy) : e.1 ∈ D ↔ e.2 ∈ D := by
      unfold D
      rw [mem_filter,mem_filter,pathBlocks_pair hs bound hit e m]
      exact ⟨fun h => ⟨h.1,_,m,.inr rfl⟩,fun h => ⟨h.1,_,m,.inl rfl⟩⟩
    have empty := hit_dummy_rest hs bound hit D both (fun _ h => (mem_filter.mp h).2)
    have incl : S ⊆ D := by
      intro z mz
      have mem := (mem_footprint _).mp (mem_filter.mp (sub mz)).1
      exact mem_filter.mpr ⟨sub mz,mem.elim (all z mz) id⟩
    have le : S ⊆ rest (pattern t.A) D D :=
      (rest_spec _ _ _).2.2 _ incl (fun v mv z mz => closed v mv z (mem_filter.mp mz).1)
    exact non.ne_empty (subset_empty.mp (empty ▸ le))
  · by_contra! all
    have a := outer_data hs bound hit
    apply non.ne_empty
    apply a.empty (fun z mz => portal_iff.mp (all z mz))
    intro z mz u mu e
    have path := List.mem_append.mpr (a.path (portal_iff.mpr mu))
    obtain ⟨w,mw,n,adj⟩ := closed z mz u (pathBlocks_mem path) (pattern_iff.mpr e)
    exact ⟨_,mw,n,pattern_iff.mp adj⟩

/-- A failed projected minor requires a nonempty closed set entirely
on the touched blocks, meeting both the original vertices and the interior.
These two witnesses need not coincide. -/
theorem failed_on_blocks (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬ Independent A (project s t x y)) :
    InnerCore t.A (pathBlocks t x y) (portals t x y) ∧
    ∃ S ⊆ pathBlocks t x y, Closed (pattern t.A) (pathBlocks t x y) S ∧
      (∃ z ∈ S, z ∈ t.path x ++ t.path y ∧ ¬ OnDummy t z) ∧
      ∃ w ∈ S, w ∉ portals t x y := by
  refine ⟨(core_iff _ _ _).mpr (Bool.eq_false_iff.mpr fun h =>
    bad (blockFringe_shortest hs bound hit h).1.1),?_⟩
  obtain ⟨sub,closed,_⟩ := rest_spec (pattern t.A) (pathBlocks t x y) (pathBlocks t x y)
  refine ⟨_,sub,closed,closed_reaches_path hs bound hit sub ?_ closed⟩
  apply nonempty_iff_ne_empty.mpr
  intro empty
  obtain ⟨ι,fi,de,L,mem,_,cols,test⟩ := hit_minor hs bound hit
  apply bad
  apply Completed.independent
  apply test.mp
  apply minor_of_support (outer_data hs bound hit).core.bi L cols
  rw [mem]
  exact hit_peel_pathBlocks hs bound hit empty

end UMP.HI.Reverse

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse Peel
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n}

theorem dry.block_core (h : dry A s k) :
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      4*j+6 ≤ (t.path x).length + (t.path y).length ∧
      ¬ Independent A (project s t x y) ∧
      InnerCore t.A (pathBlocks t x y) (portals t x y) ∧
      ∃ S ⊆ pathBlocks t x y, Closed (pattern t.A) (pathBlocks t x y) S ∧
        (∃ z ∈ S, z ∈ t.path x ++ t.path y ∧ ¬ OnDummy t z) ∧
        ∃ w ∈ S, w ∉ portals t x y := by
  obtain ⟨t,j,x,y,hit,len,bad,_⟩ := h.on_path
  exact ⟨_,_,_,_,hit,len,bad,failed_on_blocks h.1 (Nat.le_add_right _ _) hit bad⟩

end UMP.HI.Bulk
