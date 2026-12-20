import UMP.HIShellLinkResult
import UMP.HIGradeBalance

/-! # Shell compression at an actual HI contact

The cut, height, admissible terminals, scalar chart, and common matching
are obtained from one execution. All positive cuts are covered by the
same signed minor. This concerns the specified pair of spent roots.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Augment UMP.Shell.Contact
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_shells (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := (c.frozen t j).positivePart
    let W := Blocks.active A s \ spent (t.path x ++ t.path y)
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
        (L : Frozen.Selection (Vertex n r (N+1)) I)
        (σ : Equiv.Perm I) (B : Support (Vertex n r (N+1))),
      L.vertices = footprint t x y ∧ L.term t.A σ ≠ 0 ∧
      ((L.minor t.A).det ≠ 0 ↔ Completed A (project s t x y) W) ∧
      B.vertices = footprint t x y ∧ B.dummy = t.dummy ∧ B.real.card = 2*j+1 ∧
      ∀ H ∈ D.cuts, ∃ tip ∈ t.dummy, tip.1 ∈ H ∧ tip.2 ∉ H ∧
        let b := decide (Chart.excess c.base (footprint t x y) H = 1)
        let u := UMP.Shell.Contact.axis b L.row L.col
        let v := UMP.Shell.Contact.axis b L.col L.row
        let M := face b (L.minor t.A)
        let R := UMP.Shell.Contact.slots H u
        let C := UMP.Shell.Contact.slots H v
        let X := offered H u fun z => t.labeled z = true ∧
          c.height t z = c.height t tip.1 + (interior H B.real).card
        let τ := UMP.Shell.Contact.order b σ
        (M.det = (L.minor t.A).det) ∧
        ∃ q, Through R C X τ q ∧ Decomposes M R C X τ (τ q) := by
  intro c D W
  obtain ⟨I,fi,de,L,sel,rows,cols,test⟩ := hit_minor hs bound hit
  obtain ⟨σ,term⟩ := hit_term hs bound hit sel cols
  obtain ⟨B,support,dummy,size,all⟩ := hit_cut_profile hs bound hit
  refine ⟨I,fi,de,L,σ,B,sel,term,test,support,dummy,size,?_⟩
  intro H m
  obtain ⟨p,hp,front,back,read⟩ := all H m
  refine ⟨p,hp,front,back,?_⟩
  intro b u v M R C X τ
  refine ⟨face_det b _,?_⟩
  have exits : Exits M R C X := by
    apply oriented_cut rows cols
    intro ρ ne
    have matching : Matches (footprint t x y) (L.edges ρ) := sel ▸ L.matches_vertices ρ
    obtain ⟨once,prop⟩ := read _ matching ne
    refine ⟨once,fun e me cr => ?_⟩
    obtain ⟨lab,level,sign⟩ := prop _ me cr
    exact ⟨⟨lab,level⟩,sign⟩
  have nz : ∀ i, L.minor t.A (σ i) i ≠ 0 :=
    fun i => L.term_nonzero term (e := L.edge σ i) (mem_image_of_mem _ (mem_univ i))
  exact UMP.Shell.Contact.chart exits (face_nz b nz)

end UMP.HI.Reverse
