import UMP.HIPlainEmpty

/-! # Unpivoted contact geometry from an actual execution -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem plain_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (zero : t.used = 0) :
    (setup s (Blocks.active A s) N).PlainHit t j x y ∧ t.dummy = ∅ := by
  let c := setup s (Blocks.active A s) N
  have a := (metered_input hs bound k).2.2.2.2.2
  rw [hit] at a
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at a
  have ctx := a.1
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have bank : c.Bank := setup_bank bound
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have plain := start.plain bank (fun z h => (setup_lines.distinct z h).symm) tr zero
  have support : ∀ u v, Adj (chartAt A s N) u v → u ∈ c.roots ∨ u ∈ c.input := by
    obtain ⟨h,_⟩ := Certified.table_spec hs
    rw [chartAt_eq h]
    exact support_padded h
  have data := (start.stage support).trace bank tr
  refine ⟨plainHit_of_data plain ctx.2.2.1 ctx.2.2.2 (history_core _ ctx)
    ctx.1.1.entry data a,?_⟩
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have eq := List.length_eq_zero_iff.mp (log.used.symm.trans zero)
  rw [log.stored,eq]
  simp [pairs]

theorem plain_zone (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (zero : t.used = 0) :
    let v := project s t x y
    let c := setup s (Blocks.active A s) N
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    (∀ z ∈ R, zone t x y z ∧ c.base z = true) ∧
    (∀ z, z ∈ C ↔ zone t x y z ∧ c.base z = false) ∧
    (∀ z, zone t x y z → c.base z = true → z ∈ U) := by
  intro v c R C U
  have d := (plain_data hs bound hit zero).2
  obtain ⟨nd,_,bal⟩ := hit_paths hs bound hit
  have pa := paired_of_balance nd bal
  have real (i : Fin n) (b : Bool) : i ∈ touched s v ↔ zone t x y (.inl (i,b)) := by
    unfold touched v project
    rw [← Finset.symmDiff_def,symmDiff_symmDiff_cancel_left,pa.names i b,List.mem_append]
    rfl
  have part (z) : z ∈ band t s v ↔ zone t x y z ∧ c.real z = true := by
    rw [mem_band]
    have no : ¬ OnDummy t z := by simp [OnDummy,d]
    rw [or_iff_left no]
    rcases z with ⟨i,b⟩|i|q
    · simp [c,setup,real i b]
    · simp [c,setup]
    · simp [c,setup]
  have extra (z) (m : zone t x y z) (out : c.real z ≠ true) :
      z ∈ (liveRoots t).image (unitRow n N) := by
    have vis := (plain_data hs bound hit zero).1.forest.tracked.table
    obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
    have census := (setup_bank bound).census tr
    have unseen : t.known z = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have on := (census.2 z e).resolve_left out
      simp [OnDummy,d] at on
    have lab := ((vis.paths x).add (vis.paths y) _ (List.mem_append.mpr m)).resolve_left
      (by simp [unseen])
    have root := census.1 z lab unseen
    simp only [setup,List.mem_map] at root
    obtain ⟨i,_,rfl⟩ := root
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lab⟩,rfl⟩
  refine ⟨fun z h => ⟨((part z).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,?_,?_⟩
  · intro z
    change z ∈ (band t s v).filter (fun u => c.base u = false) ↔ _
    rw [mem_filter,part]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    by_contra out
    obtain ⟨i,_,e⟩ := mem_image.mp (extra z h.1 out)
    have eq := h.2
    rw [← e] at eq
    contradiction
  · intro z m b
    by_cases h : c.real z = true
    · exact mem_union_left _ (mem_filter.mpr ⟨(part _).mpr ⟨m,h⟩,b⟩)
    · exact mem_union_right _ (extra z m h)

end UMP.HI.Reverse
