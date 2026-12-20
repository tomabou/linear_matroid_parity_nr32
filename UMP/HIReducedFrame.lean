import UMP.HICutContractPhase
import UMP.HICoordSchedule

/-!
# One reduced table for every exchange at a real HI hit

The surviving pivots, reduced coefficients and positive cuts are fixed
before choosing a support or the singleton rows to consume. All names
stay in the original ambient type. The proof also applies when the
opening dictionary came from the preceding phase.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

theorem bipartite_run {V F : Type} [Field F] {base : V → Bool} {B : V → V → F}
    (ps : List (Pivot V)) (bi : Bipartite base B) :
    Bipartite base (Pivot.run B ps) := by
  induction ps generalizing B with
  | nil => exact bi
  | cons p ps ih =>
    apply ih
    intro x y ne
    by_cases nz : B x y ≠ 0
    · exact bi x y nz
    have b : B x p.col ≠ 0 := by
      intro hz
      exact ne (by simp [Pivot.eliminate,not_ne_iff.mp nz,hz])
    have c : B p.row y ≠ 0 := by
      intro hz
      exact ne (by simp [Pivot.eliminate,not_ne_iff.mp nz,hz])
    exact ⟨(bi _ _ b).1,(bi _ _ c).2⟩

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}

def keptPairs (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := ((setup s Z N).view t).retained j t.dummy

/-- A single certificate, quantified outside all exchange proposals. -/
structure Source (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) : Prop where
  log : Log (Set.range (embed n r (N+1))) (padded h (N+1)) t ps
  bi : Bipartite (setup s Z N).base (reduced (setup s Z N) t j ps)
  exactTable : Realizes h (side (survivors (setup s Z N) t j ps))
    (chart (embed n r (N+1)) (survivors (setup s Z N) t j ps)
      (reduced (setup s Z N) t j ps))
  feasible : ((setup s Z N).frozen t j).positivePart.Feasible (reduced (setup s Z N) t j ps)
  lam : ((setup s Z N).frozen t j).positivePart.Laminar
  covered : ∀ H ∈ ((setup s Z N).frozen t j).positivePart.cuts, ∀ z ∈ H, t.labeled z = true
  slice : ∀ B, ((setup s Z N).view t).Slice j (setup s Z N).roots.toFinset
      (originals (embed n r (N+1))) t.dummy B →
    ((setup s Z N).frozen t j).Labels ((setup s Z N).view t).time B ∧
      ((setup s Z N).frozen t j).positivePart.Admissible B

theorem hit_source [DecidableEq F] (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ ps, Source h t j ps := by
  have hs := h.independent
  obtain ⟨_,ps,log,_,_,_,_,real,feas,_⟩ := hit_tables hs bound hit
  obtain ⟨clock,_,_,_,read⟩ := hit_full hs bound hit
  have facts := (hit_frozen_input hs bound hit).2.2.2.2
  rw [chartAt_eq h] at log
  refine ⟨ps,log,bipartite_run _ (outer_data hs bound hit).core.bi,real,feas,?_,?_,read⟩
  · exact fun H h K g => clock.laminar H (mem_filter.mp h).1 K (mem_filter.mp g).1
  · exact fun H h => facts.blocks.covered H (mem_filter.mp h).1

/-- Normalization only changes the statement about the input basis. -/
theorem Source.original {h : Completed A s Z} {g : Completed (Coord.normal h) s Z}
    (src : Source g t j ps) : Source h t j ps := by
  have eq : padded g (N+1) = padded h (N+1) := by
    rw [← fill_eq,← fill_eq,Coord.same_table h (Subset.refl _) h g]
  refine ⟨eq ▸ src.log,src.bi,⟨src.exactTable.unit,?_⟩,src.feasible,src.lam,src.covered,
    src.slice⟩
  intro i z hz
  rw [← Coord.same_table h (Subset.refl _) h g]
  exact src.exactTable.entry i z hz

theorem schedule_source [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y) :
    ∃ ps, Source h t j ps := by
  rw [schedule_normal h good] at hit
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨g,_⟩ := Certified.table_spec hs
  have given : ∃ g : Completed (Coord.normal h) s (Blocks.active (Coord.normal h) s),
      ∃ ps, Source g t j ps := ⟨g,hit_source g bound hit⟩
  rw [Coord.active h] at given
  obtain ⟨g,ps,src⟩ := given
  exact ⟨ps,src.original⟩

variable {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

def region (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) :=
  band {t with dummy := keptPairs s Z t j} s v

/-- W always denotes *remaining* singletons. -/
structure Frame (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r))
    (a : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (L : Frozen.Selection (Node n r N) I) (B : Support (Node n r N)) : Prop where
  src : Source h t j ps
  rows : ∀ i, (setup s Z N).base (L.row i) = true
  cols : ∀ i, (setup s Z N).base (L.col i) = false
  test : (L.minor (reduced (setup s Z N) t j ps)).det ≠ 0 ↔ Completed A v W
  cover : L.vertices = B.vertices
  vertex : L.vertices = region s Z t j v ∪ (Z \ W).image (unitRow n N)
  roots : B.singles.card = 2*a
  mass : B.real.card = a*(2*j+1)
  stored : B.dummy = keptPairs s Z t j
  real : B.real = (touched s v).image realPair
  singles : B.singles = (Z \ W).image (unitRow n N)
  labels : ((setup s Z N).frozen t j).Labels ((setup s Z N).view t).time B
  adm : ((setup s Z N).frozen t j).positivePart.Admissible B

theorem Source.kept (src : Source h t j ps) :
    pairs (survivors (setup s Z N) t j ps) = keptPairs s Z t j :=
  retained src.log.stored

theorem Source.injective (src : Source h t j ps) :
    Function.Injective (names (embed n r (N+1)) (survivors (setup s Z N) t j ps)) :=
  src.log.chain.names_injective embed_injective _

theorem Source.vertices (src : Source h t j ps)
    (e : ↥(removed s v Z W) ≃ Fresh s v) :
    (place src.injective (Dictionary.view e (side (survivors (setup s Z N) t j ps)))).vertices =
      region s Z t j v ∪ (Z \ W).image (unitRow n N) := by
  let E := embed n r (N+1)
  rw [place_vertices]
  ext z
  rw [mem_image,mem_union,region,mem_band,mem_image,onDummy_iff (z := {t with dummy := keptPairs s Z t j}) E src.kept.symm]
  constructor
  · rintro ⟨(⟨i,b⟩|l|⟨i,b⟩),mem,rfl⟩
    · exact .inl (.inl ⟨i,(mem_view_real e _ _ _).mp mem,b,rfl⟩)
    · exact .inr ⟨l,(mem_view_single e _ _).mp mem,rfl⟩
    · exact .inl (.inr ⟨i,b,rfl⟩)
  · rintro ((⟨i,mem,b,rfl⟩|⟨i,b,rfl⟩)|⟨l,mem,rfl⟩)
    · exact ⟨_,(mem_view_real e _ i b).mpr mem,rfl⟩
    · exact ⟨_,mem_view_dummy e _ i b,rfl⟩
    · exact ⟨_,(mem_view_single e _ l).mpr mem,rfl⟩

theorem Source.materialize (src : Source h t j ps)
    (sh : Shape s v j a) (sub : W ⊆ Z) (size : (Z \ W).card = 2*a)
    (e : ↥(removed s v Z W) ≃ Fresh s v) :
    let qs := survivors (setup s Z N) t j ps
    Frame h t j ps v W a (place src.injective (Dictionary.view e (side qs)))
      (chosen e (embed n r (N+1)) qs) := by
  let c := setup s Z N
  let B := reduced c t j ps
  have bi := chart_sides (t := {t with A := B}) src.exactTable src.bi src.injective e
  obtain ⟨sing,len⟩ := chosen_counts e src.injective
  obtain ⟨labels,adm⟩ := src.slice _ (src.log.slice e setup_layout j)
  refine ⟨src,bi.1,bi.2,src.exactTable.exchange_iff e sub,chosen_vertices e src.injective,
    src.vertices e,
    sing.trans size,len.trans sh.dist,(dummy_eq e).trans src.kept,?_,?_,labels,adm⟩
  · simp only [Reverse.chosen,push,support,image_image]
    rfl
  · simp only [Reverse.chosen,push,support,image_image]
    rfl

theorem Frame.length (f : Frame h t j ps v W a L B) :
    (B.real.card : ℤ) = a * ((setup s Z N).frozen t j).positivePart.d := by
  change (B.real.card : ℤ) = a * (2*(j:ℤ)+1)
  rw [f.mass]
  push_cast
  rfl

end UMP.HI.PhaseLink.Reduced
