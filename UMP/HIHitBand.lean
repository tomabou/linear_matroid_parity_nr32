import UMP.HIPeelExtend

/-! # Separating mandatory and optional rows of a contact -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Augment
variable {ps : List (Pivot (Vertex n r (N+1)))} {Z W : Finset (Fin r)}
  {v : UMP.Selection n}

def unitRow (n N : ℕ) (i : Fin r) : Vertex n r (N+1) := .inr (.inl i)

theorem unitRow_inj : Function.Injective (unitRow (r := r) n N) :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)

def band (t : State (Vertex n r (N+1)) F) (s v : UMP.Selection n) :=
  ((touched s v ×ˢ (univ : Finset Bool)).image Sum.inl) ∪
    t.dummy.biUnion (fun e => {e.1,e.2})

def required (t : State (Vertex n r (N+1)) F) (s v : UMP.Selection n) :=
  (band t s v).filter (fun z => (setup s ∅ N).base z = true)

def incoming (t : State (Vertex n r (N+1)) F) (s v : UMP.Selection n) :=
  (band t s v).filter (fun z => (setup s ∅ N).base z = false)

omit [Field F] [DecidableEq F] in
theorem mem_band {z : Vertex n r (N+1)} :
    z ∈ band t s v ↔ (∃ i ∈ touched s v, ∃ b, Sum.inl (i,b) = z) ∨ OnDummy t z := by
  simp only [band,mem_union,mem_image,mem_product,mem_univ,and_true,mem_biUnion,mem_insert,
    mem_singleton,OnDummy]
  constructor
  · rintro (⟨⟨i,b⟩,m,e⟩|h)
    · exact .inl ⟨i,m,b,e⟩
    · exact .inr h
  · rintro (⟨i,m,b,e⟩|h)
    · exact .inl ⟨(i,b),m,e⟩
    · exact .inr h

omit [DecidableEq F] in
theorem Log.band_disjoint {M} (log : Log (Set.range (embed n r (N+1))) M t ps) :
    Disjoint (required t s v) (Z.image (unitRow n N)) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rcases mem_band.mp (mem_filter.mp hz).1 with ⟨_,_,_,e⟩|d
  · cases e
  · exact log.not_original (.inr i) d

omit [DecidableEq F] in
theorem Log.band_vertices {M} (log : Log (Set.range (embed n r (N+1))) M t ps)
    (e : ↥(removed s v Z W) ≃ Fresh s v) :
    (place (log.chain.separate.names embed_injective) (Dictionary.view e (side ps))).vertices =
      band t s v ∪ (Z \ W).image (unitRow n N) := by
  let E := embed n r (N+1)
  rw [place_vertices]
  ext z
  rw [mem_image,mem_union,mem_band,mem_image,onDummy_iff E log.stored]
  constructor
  · rintro ⟨(⟨i,b⟩|l|⟨i,b⟩),mem,rfl⟩
    · exact .inl (.inl ⟨i,(mem_view_real e _ _ _).mp mem,b,rfl⟩)
    · exact .inr ⟨l,(mem_view_single e _ _).mp mem,rfl⟩
    · exact .inl (.inr ⟨i,b,rfl⟩)
  · rintro ((⟨i,mem,b,rfl⟩|⟨i,b,rfl⟩)|⟨l,mem,rfl⟩)
    · exact ⟨_,(mem_view_real e _ i b).mpr mem,rfl⟩
    · exact ⟨_,mem_view_dummy e _ i b,rfl⟩
    · exact ⟨_,(mem_view_single e _ l).mpr mem,rfl⟩

omit [Field F] [DecidableEq F] in
theorem split_band {ι : Type} [Fintype ι] {L : Frozen.Selection (Vertex n r (N+1)) ι}
    (all : L.vertices = band t s v ∪ Z.image (unitRow n N))
    (rows : ∀ i, (setup s W N).base (L.row i) = true)
    (cols : ∀ i, (setup s W N).base (L.col i) = false) :
    univ.image L.row = required t s v ∪ Z.image (unitRow n N) ∧
    univ.image L.col = incoming t s v := by
  have sides (b : Bool) :
      L.vertices.filter (fun z => (setup s ∅ N).base z = b) =
        if b then univ.image L.row else univ.image L.col := by
    ext z
    rw [mem_filter,Frozen.Selection.vertices,mem_union]
    have r : z ∈ univ.image L.row → (setup s ∅ N).base z = true := by
      intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact rows i
    have c : z ∈ univ.image L.col → (setup s ∅ N).base z = false := by
      intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact cols i
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> grind
  have u := sides true
  have w := sides false
  rw [all,filter_union] at u w
  simp [filter_image,unitRow,setup] at u w
  exact ⟨u.symm,w.symm⟩

end UMP.HI.Reverse
