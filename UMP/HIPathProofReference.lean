import UMP.HIPathProofDistinct
import UMP.HIContactTerm

/-! # A reference term which uses just the off-path dummy diagonals -/

namespace UMP.HI.Reverse
open Frozen Config Finset
variable {V F : Type} [Field F] [DecidableEq V] {t : State V F} {p : List V} {x y : V}

def ReferenceEdge (t : State V F) (p : List V) (x y : V) : Prop :=
  (x ∈ p ∧ y ∈ p ∧ (x,y) ∉ t.dummy ∧ (y,x) ∉ t.dummy) ∨
    (x ∉ p ∧ y ∉ p ∧ ((x,y) ∈ t.dummy ∨ (y,x) ∈ t.dummy))

def referenceTable (t : State V F) (p : List V) (x y : V) :=
  if x ∈ p then if y ∈ p then skipDiagonal t x y else 0
  else if y ∈ p then 0 else if (x,y) ∈ t.dummy ∨ (y,x) ∈ t.dummy then t.A x y else 0

theorem reference_iff : referenceTable t p x y ≠ 0 ↔ t.A x y ≠ 0 ∧ ReferenceEdge t p x y := by
  unfold referenceTable skipDiagonal ReferenceEdge
  split_ifs <;> simp_all
  tauto

end UMP.HI.Reverse

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
open Frozen

theorem hit_reference (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Frozen.Selection (Vertex n r (N+1)) ι} (sel : L.vertices = footprint t x y)
    (cols : ∀ i, (setup s (Blocks.active A s) N).base (L.col i) = false) :
    ∃ σ, L.term t.A σ ≠ 0 ∧
      ∀ i, ReferenceEdge t (t.path x ++ t.path y) (L.row (σ i)) (L.col i) := by
  classical
  let P := t.path x ++ t.path y
  let B := referenceTable t P
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have d := outer_data hs bound hit
  have initial : HasCover B P.toFinset := by
    obtain ⟨M,mt,h⟩ := hit_off_diagonal hs bound hit
    refine ⟨M,mt,fun e he => ?_⟩
    obtain ⟨nz,m,l⟩ := h e he
    have a : e.1 ∈ P := List.mem_toFinset.mp m
    have b : e.2 ∈ P := List.mem_toFinset.mp l
    exact ⟨by simpa [B,referenceTable,a,b] using nz,m,l⟩
  let keep (p : Pivot (Vertex n r (N+1))) := decide (tip p ∉ P)
  have unit (p) (m : p ∈ ps) : (tip p,bud p) ∈ t.dummy :=
    log.stored.symm ▸ mem_pairs.mpr ⟨_,m,names_pair _⟩
  have both (p) (m : p ∈ ps) : tip p ∈ P ↔ bud p ∈ P := by
    simp only [P,List.mem_append]
    exact or_congr (hit_dummy_path hs bound hit d.lx (unit _ m)).2
      (hit_dummy_path hs bound hit d.ly (unit _ m)).2
  have diag (p) (h : p ∈ ps.filter keep) : B p.row p.col ≠ 0 := by
    obtain ⟨m,v⟩ := List.mem_filter.mp h
    have out : tip p ∉ P := of_decide_eq_true v
    have out' := mt (both p m).mpr out
    refine reference_iff.mpr ⟨diagonal_of_reverse log.built.reverse m,.inr ?_⟩
    have e := unit p m
    cases eq : p.tipRow <;> simp [tip,bud,eq] at out out' e <;> simp [out,out',e]
  have bi : Bipartite (setup s (Blocks.active A s) N).base B :=
    fun u v h => d.core.bi _ _ (reference_iff.mp h).1
  obtain ⟨W,⟨M,c,edges⟩,eq⟩ := initial.extend bi (log.chain.separate.apart.filter keep)
    diag (fun p m => by simpa using both p (List.mem_filter.mp m).1)
  have same : L.vertices = W := by
    ext z
    rw [sel,mem_footprint,eq,List.mem_toFinset]
    change z ∈ P ∨ OnDummy t z ↔ _
    by_cases present : z ∈ P
    · simp [present]
    rw [or_iff_right present,or_iff_right present]
    constructor
    · rintro ⟨e,m,h⟩
      rw [log.stored] at m
      obtain ⟨p,mp,he⟩ := mem_pairs.mp m
      rw [names_pair] at he
      subst e
      refine ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true ?_⟩,h⟩
      rcases h with rfl|rfl
      · exact present
      · exact mt (both p mp).mp present
    · rintro ⟨p,m,h⟩
      exact ⟨_,unit p (List.mem_filter.mp m).1,h⟩
  rw [← same] at c
  obtain ⟨σ,hσ,nz⟩ := Frozen.Selection.term_of_matching c cols d.core.bi
    (fun e h => (reference_iff.mp (edges _ h).1).1)
  refine ⟨σ,nz,fun i => ?_⟩
  have m : L.edge σ i ∈ M := hσ ▸ mem_image_of_mem (L.edge σ) (mem_univ i)
  exact (reference_iff.mp (edges _ m).1).2

end UMP.HI.Reverse
