import UMP.HIColumnPivotBand

/-! # The column test alone answers every proposal on the hit state

A complete reversal recovers all the original entries of the opening
rectangle. A partial reversal leaves an equivalent rectangular test.
The selection need not retain the previous span or have the right size. -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel Dictionary Cover Layers Opening
variable {F : Type} [Field F] {n r N j k : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
    {M : Vertex n r (N+1) → Vertex n r (N+1) → F}
    {ps : List (Pivot (Vertex n r (N+1)))}

theorem Log.unpivot_test (log : Log (Set.range (embed n r (N+1))) M t ps)
    (bi : Bipartite (setup s ∅ N).base t.A) (v : UMP.Selection n)
    (Z : Finset (Fin r)) :
    Free t.A (required t s v ∪ Z.image (unitRow n N)) (incoming t s v) ↔
      Free M (ends r N (s \ v) ∪ Z.image (unitRow n N)) (ends r N (v \ s)) := by
  obtain ⟨r0,c0⟩ := log.chain.separate.coordinates
  have sub (p) (m : p ∈ ps) :
      p.row ∈ required t s v ∪ Z.image (unitRow n N) ∧ p.col ∈ incoming t s v :=
    ⟨mem_union_left _ (log.coordinates bi p m).1,(log.coordinates bi p m).2⟩
  obtain ⟨rows,cols⟩ := log.clean_band bi v Z
  rw [free_run log.built.reverse r0 c0 sub,rows,cols]
  apply free_congr
  intro a ha b hb
  obtain ⟨q,_,rfl⟩ := mem_image.mp hb
  have h : a ∈ Set.range (embed n r (N+1)) := by
    rcases mem_union.mp ha with m|m
    · obtain ⟨p,_,rfl⟩ := mem_image.mp m
      exact ⟨.inl p,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact ⟨.inr i,rfl⟩
  exact log.chain.restore h ⟨.inl q,rfl⟩

variable [DecidableEq F]

theorem hit_columns (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (v : UMP.Selection n) :
    Free t.A (required t s v ∪ (liveRoots t).image (unitRow n N)) (incoming t s v) ↔
      Independent A v := by
  obtain ⟨_,log⟩ := hit_log hs bound hit
  rw [hit_roots hs bound hit,log.unpivot_test (s := s) (outer_data hs bound hit).core.bi]
  exact opening_iff hs

theorem hit_columns_run (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (v : UMP.Selection n)
    (log : Log (Set.range (embed n r (N+1))) M t ps)
    (del : Pivot (Vertex n r (N+1)) → Bool) :
    let qs := ps.filter del
    let R := required t s v \ (qs.map Pivot.row).toFinset
    let C := incoming t s v \ (qs.map Pivot.col).toFinset
    Free (Pivot.run t.A qs) (R ∪ (liveRoots t).image (unitRow n N)) C ↔
      Independent A v := by
  intro qs R C
  have rev := log.built.reverse.filtered del
  have sep : Separate (Set.range (embed n r (N+1))) qs :=
    ⟨fun p m => log.chain.separate.reserved p (List.mem_filter.mp m).1,
      fun p m => log.chain.separate.both p (List.mem_filter.mp m).1,
      log.chain.separate.apart.filter _⟩
  obtain ⟨rows,cols⟩ := sep.coordinates
  have inside (q) (m : q ∈ qs) : q.row ∈ required t s v ∧ q.col ∈ incoming t s v :=
    log.coordinates (outer_data hs bound hit).core.bi q (List.mem_filter.mp m).1
  let Z := (liveRoots t).image (unitRow n N)
  have more (q) (m : q ∈ qs) : q.row ∈ required t s v ∪ Z ∧ q.col ∈ incoming t s v :=
    ⟨mem_union_left _ (inside q m).1,(inside q m).2⟩
  have keep : (required t s v ∪ Z) \ (qs.map Pivot.row).toFinset = R ∪ Z := by
    rw [union_sdiff_distrib]
    congr 1
    apply sdiff_eq_self_of_disjoint
    apply disjoint_left.mpr
    intro z hz m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact disjoint_left.mp log.band_disjoint (inside q mq).1 hz
  have tr := free_run rev rows cols more
  rw [keep] at tr
  exact tr.symm.trans (hit_columns hs bound hit v)

theorem hit_columns_hull (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (v : UMP.Selection n)
    (log : Log (Set.range (embed n r (N+1))) M t ps) :
    let U := hull t.A (seeds t s v) ps
    let R := required t s v ∩ U
    let C := incoming t s v ∩ U
    Free t.A (R ∪ (liveRoots t).image (unitRow n N)) C ↔ Independent A v := by
  intro U R C
  have bi := (outer_data hs bound hit).core.bi
  obtain ⟨rr,cc⟩ := log.restrict_hull (s := s) bi v
  obtain ⟨incl,closed,_⟩ := hull_spec bi log.built.reverse (seeds t s v)
  let qs := ps.filter fun p => decide (p.row ∉ U)
  have keep : ∀ i ∈ U, ∀ l ∈ U, Pivot.run t.A qs i l = t.A i l :=
    closed.unchanged log.built.reverse
  have rows : R ∪ (liveRoots t).image (unitRow n N) ⊆ U :=
    union_subset inter_subset_right (Subset.trans subset_union_right incl)
  have test := hit_columns_run hs bound hit v log (fun p => decide (p.row ∉ U))
  change Free (Pivot.run t.A qs)
    ((required t s v \ (qs.map Pivot.row).toFinset) ∪ (liveRoots t).image (unitRow n N))
    (incoming t s v \ (qs.map Pivot.col).toFinset) ↔ Independent A v at test
  rw [rr,cc] at test
  exact (free_congr fun _ mi _ ml => (keep _ (rows mi) _ (mem_inter.mp ml).2).symm).trans test

end UMP.HI.Reverse
