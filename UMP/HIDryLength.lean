import UMP.HIDryPair

/-! # A failed hit must exceed the length of its real lines and two roots by at least two -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem dirty_length (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬Independent A (project s t x y)) :
    4*j + 6 ≤ (t.path x).length + (t.path y).length := by
  let c := setup s (Blocks.active A s) N
  let p := t.path x ++ t.path y
  let real := (p.filter c.real).toFinset
  let roots := (spent p).image (unitRow n N)
  obtain ⟨e,m,ne,both⟩ := dirty_pair hs bound hit bad
  let pair := ({e.1,e.2} : Finset (Vertex n r (N+1)))
  obtain ⟨nd,mass,_⟩ := hit_paths hs bound hit
  have cr : real.card = 2 * (2*j+1) := by
    unfold real
    rw [List.toFinset_card_of_nodup (nd.filter _)]
    exact mass
  have cu : roots.card = 2 := by
    unfold roots
    rw [card_image_of_injective _ unitRow_inj]
    exact (hit_spent hs bound hit).2
  have cp : pair.card = 2 := by simp [pair,ne]
  have dis : Disjoint real roots := by
    apply disjoint_left.mpr
    intro v hv hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    simp [real,c,setup,unitRow] at hv
  obtain ⟨_,log⟩ := hit_log hs bound hit
  have sep : Disjoint (real ∪ roots) pair := by
    apply disjoint_left.mpr
    intro v hv hu
    have dummy : OnDummy t v := ⟨e,m,by simpa [pair] using hu⟩
    rcases mem_union.mp hv with q|q
    · rcases v with a|a
      · exact log.not_original (.inl a) dummy
      · simp [real,c,setup] at q
    · obtain ⟨i,_,rfl⟩ := mem_image.mp q
      exact log.not_original (.inr i) dummy
  have sub : (real ∪ roots) ∪ pair ⊆ p.toFinset := by
    intro v hv
    rcases mem_union.mp hv with q|q
    · rcases mem_union.mp q with a|a
      · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp a)).1
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
        exact (mem_filter.mp hi).2
    · simp only [pair,mem_insert,mem_singleton] at q
      rw [List.mem_toFinset,List.mem_append]
      rcases q with rfl|rfl <;> tauto
  have le := card_le_card sub
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis,cu,cr,cp,
    List.toFinset_card_of_nodup nd,List.length_append] at le
  omega

theorem short_path_gain (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (short : (t.path x).length + (t.path y).length < 4*j + 6) :
    Shortest A s (project s t x y) := by
  have ind : Independent A (project s t x y) :=
    Classical.byContradiction fun bad => short.not_ge (dirty_length hs bound hit bad)
  exact hit_shortest hs bound hit ((hit_check hs bound hit).trans (rankTest_iff.mpr ind))

end UMP.HI.Reverse
