import UMP.HIPivotProofQuiet

/-! # Exact tests on the smallest tip-closed part of the returned table

Both rectangular tests use the *original entries of the hit state*.
Their initial coordinates are the real exchanged vertices and the live
singleton rows. The reduction does not require any interior matching. -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel Dictionary Cover Layers
variable {F : Type} [Field F]
    {n r N j k : ℕ} {s v : UMP.Selection n}
    {B : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
    {M : Vertex n r (N+1) → Vertex n r (N+1) → F}
    {qs : List (Pivot (Vertex n r (N+1)))}

def seeds (t : State (Vertex n r (N+1)) F) (s v : UMP.Selection n) :
    Finset (Vertex n r (N+1)) :=
  ((touched s v ×ˢ (univ : Finset Bool)).image Sum.inl) ∪
    (liveRoots t).image (unitRow n N)

omit [Field F] in
theorem seeds_original : ↑(seeds t s v) ⊆ Set.range (embed n r (N+1)) := by
  intro z hz
  rcases mem_union.mp hz with a|a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact ⟨.inl i,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact ⟨.inr i,rfl⟩

theorem Log.cover_band (log : Log (Set.range (embed n r (N+1))) M t qs)
    (bi : Bipartite (setup s ∅ N).base t.A)
    (z) (h : z ∈ band t s v) :
    z ∈ seeds t s v ∨ ∃ p ∈ qs,
      (p.row = z ∧ (setup s ∅ N).base z = true) ∨
      (p.col = z ∧ (setup s ∅ N).base z = false) := by
  rcases mem_band.mp h with ⟨i,m,b,rfl⟩|⟨e,m,h⟩
  · exact .inl (mem_union_left _ (mem_image.mpr
      ⟨(i,b),mem_product.mpr ⟨m,mem_univ _⟩,rfl⟩))
  rw [log.stored] at m
  obtain ⟨p,hp,he⟩ := mem_pairs.mp m
  rw [names_pair] at he
  subst e
  obtain ⟨r,c⟩ := bi _ _ (diagonal_of_reverse log.built.reverse hp)
  have zc : z = p.row ∨ z = p.col := by
    cases e : p.tipRow <;> simpa [tip,bud,e,or_comm] using h
  refine .inr ⟨p,hp,?_⟩
  rcases zc with rfl|rfl
  · exact .inl ⟨rfl,r⟩
  · exact .inr ⟨rfl,c⟩

variable [DecidableEq F]

theorem Log.restrict_hull (log : Log (Set.range (embed n r (N+1))) M t qs)
    (bi : Bipartite (setup s ∅ N).base t.A) (v : UMP.Selection n) :
    let U := hull t.A (seeds t s v) qs
    let ps := qs.filter fun p => decide (p.row ∉ U)
    required t s v \ (ps.map Pivot.row).toFinset = required t s v ∩ U ∧
    incoming t s v \ (ps.map Pivot.col).toFinset = incoming t s v ∩ U := by
  intro U ps
  have sub : seeds t s v ⊆ U := (hull_spec bi log.built.reverse _).1
  constructor
  · apply restrict_coordinate Pivot.row _ (fun _ _ => Iff.rfl)
    intro z m
    obtain ⟨mz,side⟩ := mem_filter.mp m
    rcases log.cover_band bi z mz with a|⟨p,hp,⟨e,_⟩|⟨_,bad⟩⟩
    · exact .inl (sub a)
    · exact .inr ⟨_,hp,e⟩
    · exact Bool.noConfusion (side.symm.trans bad)
  · apply restrict_coordinate Pivot.col _
      (fun _ hp => (log.chain.separate.hull_pair bi log.built.reverse seeds_original hp).symm)
    intro z m
    obtain ⟨mz,side⟩ := mem_filter.mp m
    rcases log.cover_band bi z mz with a|⟨p,hp,⟨_,bad⟩|⟨e,_⟩⟩
    · exact .inl (sub a)
    · exact Bool.noConfusion (side.symm.trans bad)
    · exact .inr ⟨_,hp,e⟩

theorem hit_free_hull (hs : Independent B s) (bound : 2*n ≤ N)
    (hit : (execute B s N k).1 = .hit t j x y)
    (log : Log (Set.range (embed n r (N+1))) M t qs) :
    let v := project s t x y
    let U := hull t.A (seeds t s v) qs
    let R := required t s v ∩ U
    let C := incoming t s v ∩ U
    Independent B v ↔ Free (fun i l => t.A l i) C R ∧
      Free t.A (R ∪ (liveRoots t).image (unitRow n N)) C := by
  intro v U R C
  have bi := (outer_data hs bound hit).core.bi
  obtain ⟨rr,cc⟩ := log.restrict_hull (s := s) bi v
  obtain ⟨incl,closed,_⟩ := hull_spec bi log.built.reverse (seeds t s v)
  let ps := qs.filter fun p => decide (p.row ∉ U)
  have keep : ∀ i ∈ U, ∀ l ∈ U, Pivot.run t.A ps i l = t.A i l :=
    closed.unchanged log.built.reverse
  have rows : R ∪ (liveRoots t).image (unitRow n N) ⊆ U :=
    union_subset inter_subset_right (Subset.trans subset_union_right incl)
  have test := hit_free_run hs bound hit log (fun p => decide (p.row ∉ U))
  change Independent B v ↔
    Free (fun i l => Pivot.run t.A ps l i) (incoming t s v \ (ps.map Pivot.col).toFinset)
      (required t s v \ (ps.map Pivot.row).toFinset) ∧ _ at test
  rw [rr,cc] at test
  exact test.trans (and_congr
    (free_congr fun _ mi _ ml => keep _ (mem_inter.mp ml).2 _ (mem_inter.mp mi).2)
    (free_congr fun _ mi _ ml => keep _ (rows mi) _ (mem_inter.mp ml).2))

end UMP.HI.Reverse
