import UMP.HIInnerOrder

/-! # Restriction to the blocks met by the two arms of the hit -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Peel Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

def pathBlocks (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :=
  (footprint t x y).filter fun z =>
    ∃ w ∈ t.path x ++ t.path y, t.block z = t.block w

omit [Field F] [DecidableEq F] in
theorem pathBlocks_mem {v : Vertex n r (N+1)} (h : v ∈ t.path x ++ t.path y) :
    v ∈ pathBlocks t x y :=
  mem_filter.mpr ⟨(mem_footprint _).mpr (.inl h),v,h,rfl⟩

omit [Field F] [DecidableEq F] in
theorem pathBlocks_same {u v : Vertex n r (N+1)}
    (h : u ∈ pathBlocks t x y) (e : t.block v = t.block u) (m : v ∈ footprint t x y) :
    v ∈ pathBlocks t x y := by
  obtain ⟨_,w,hw,eq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,w,hw,e.trans eq⟩

theorem hit_peel_pathBlocks (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (empty : rest (pattern t.A) (pathBlocks t x y) (pathBlocks t x y) = ∅) :
    rest (pattern t.A) (footprint t x y) (footprint t x y) = ∅ := by
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have r := log.built.reverse
  have both (p) (m : p ∈ ps) : tip p ∈ footprint t x y ∧ bud p ∈ footprint t x y := by
    have mem : (tip p,bud p) ∈ t.dummy := by
      rw [log.stored]
      exact mem_pairs.mpr ⟨_,m,by cases e : p.tipRow <;> simp [Model.Frame.Named,tip,bud,e]⟩
    exact ⟨(mem_footprint _).mpr (.inr ⟨_,mem,.inl rfl⟩),
      (mem_footprint _).mpr (.inr ⟨_,mem,.inr rfl⟩)⟩
  apply peel_omitted (outer_data hs bound hit).core.bi r (filter_subset _ _) both _ _ empty
  · intro z mz
    rcases (mem_footprint _).mp mz with h|⟨e,m,v⟩
    · exact .inl (pathBlocks_mem h)
    rw [log.stored] at m
    obtain ⟨p,mp,rfl⟩ := mem_pairs.mp m
    refine .inr ⟨p,mp,?_⟩
    cases b : p.tipRow <;> simpa [Model.Frame.Named,tip,bud,b] using v
  · intro p m
    obtain ⟨a,b⟩ := both p m
    by_cases q : tip p ∈ pathBlocks t x y
    · have e := log.confined p m _ (diagonal_edge (diagonal_of_reverse r m))
      exact .inl ⟨q,pathBlocks_same q e.symm b⟩
    · exact .inr fun w hw e => q (pathBlocks_same hw (log.confined p m _ e) a)

def blockFringe (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :=
  Config.interior t.A (pathBlocks t x y) (portals t x y)

theorem blockFringe_completed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (ok : blockFringe t x y) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) := by
  obtain ⟨ι,fi,de,L,mem,_,cols,test⟩ := hit_minor hs bound hit
  have a := outer_data hs bound hit
  apply test.mp
  apply minor_of_support a.core.bi L cols
  rw [mem]
  apply hit_peel_pathBlocks hs bound hit
  exact a.reduce (fun _ m => pathBlocks_mem (List.mem_append.mpr (a.path m))) ok

theorem blockFringe_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (ok : blockFringe t x y) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (blockFringe_completed hs bound hit ok).independent))

end UMP.HI.Reverse
