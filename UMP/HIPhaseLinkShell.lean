import UMP.HIPhaseLinkFrame

/-! # Exact signed shell partition after any number of same-length gains

Neither a reference permutation nor a nonzero determinant is assumed.
Every cut contributes an identity on the same minor of the original
contact. The sum includes every eligible terminal on the current side.
-/

namespace UMP.HI.PhaseLink
open Dictionary Config Cover Layers Finset Frozen Augment Peel Reverse Bulk
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a : ℕ}
    {s u v : UMP.Selection n} {D W : Finset (Fin r)} {l : List (UMP.Selection n)}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

theorem Frame.length (f : Frame A s v D t j a L B) :
    (B.real.card : ℤ) = a * ((setup s (Blocks.active A s) N).frozen t j).positivePart.d := by
  change (B.real.card : ℤ) = a * (2*(j:ℤ)+1)
  rw [f.mass]
  push_cast
  rfl

theorem Frame.profile (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let P := (c.frozen t j).positivePart
    ∀ H ∈ P.cuts, ∃ p ∈ t.dummy, p.1 ∈ H ∧ p.2 ∉ H ∧
      ∀ M, Matches L.vertices M → (∀ e ∈ M, t.A e.1 e.2 ≠ 0) →
        (∃! e, e ∈ M ∧ Cross H e) ∧
        ∀ e ∈ M, Cross H e →
          t.labeled (exposed H e) = true ∧
          c.height t (exposed H e) = c.height t p.1 + (interior H B.real).card ∧
          Chart.excess c.base L.vertices H =
            (if c.base (exposed H e) then 1 else -1) := by
  intro c P
  obtain ⟨clock,_,_,feas,_⟩ := hit_full hs bound hit
  have facts := (hit_frozen_input hs bound hit).2.2.2.2
  have lam : P.Laminar := fun H h K g =>
    clock.laminar H (mem_filter.mp h).1 K (mem_filter.mp g).1
  intro H hH
  obtain ⟨old,pos⟩ := mem_filter.mp hH
  obtain ⟨p,hp,hl,hr,_⟩ := f.labels.tip H old pos
  have px : Cross H p := fun h => hr (h.mp hl)
  refine ⟨p,f.stored ▸ hp,hl,hr,?_⟩
  intro M hm nz
  have mat : Matches B.vertices M := f.cover ▸ hm
  have tight := (f.adm.bound_and_equality mat f.roots
    (fun e he => feas _ _ (nz e he))).2.mp f.length
  refine ⟨tight.unique_crossing hH,?_⟩
  intro e he hx
  have bi (q) (hq : q ∈ M) : c.base q.1 = true ∧ c.base q.2 = false :=
    (outer_data hs bound hit).core.bi _ _ (nz q hq)
  have side := tight.excess_eq hm bi hH he hx
  have lev := f.adm.exposure mat tight lam hH he hx hp px
  have lab : t.labeled (exposed H e) = true := facts.blocks.covered _ old _ (exposed_mem hx)
  have lp : t.labeled p.1 = true := facts.blocks.covered _ old _ hl
  refine ⟨lab,?_,?_⟩
  case refine_2 =>
    rw [side]
    by_cases a : e.1 ∈ H <;> by_cases b : e.2 ∈ H <;>
      simp [exposed,Frozen.hit,Cross,a,b,(bi _ he).1,(bi _ he).2] at hx ⊢
  rw [show exposed H p = p.1 from ite_eq_left hl] at lev
  change Model.Status.price j (c.status t (exposed H e)) =
    Model.Status.price j (c.status t p.1) + ↑(interior H B.real).card at lev
  simp only [status,lab,lp,↓reduceIte,Model.Status.price] at lev
  omega

open UMP.Shell.Contact

theorem Frame.shells (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let P := (c.frozen t j).positivePart
    ∀ H ∈ P.cuts, ∃ p ∈ t.dummy, p.1 ∈ H ∧ p.2 ∉ H ∧
      let b := decide (Chart.excess c.base L.vertices H = 1)
      let u := UMP.Shell.Contact.axis b L.row L.col
      let w := UMP.Shell.Contact.axis b L.col L.row
      let M := face b (L.minor t.A)
      let R := slots H u
      let C := slots H w
      let X := offered H u fun z => t.labeled z = true ∧
        c.height t z = c.height t p.1 + (interior H B.real).card
      let z := ∑ i ∈ X, (slice M R C i).det
      UMP.Shell.Contact.Exits M R C X ∧
      z = (L.minor t.A).det ∧
      (z ≠ 0 ↔ Completed A v (Blocks.active A s \ D)) := by
  intro c P H m
  obtain ⟨p,hp,front,back,read⟩ := f.profile hs bound hit H m
  refine ⟨p,hp,front,back,?_⟩
  intro b u w M R C X z
  have exits : UMP.Shell.Contact.Exits M R C X := by
    apply oriented_cut f.rows f.cols
    intro ρ ne
    obtain ⟨once,prop⟩ := read _ (L.matches_vertices ρ) ne
    refine ⟨once,fun e me cr => ?_⟩
    obtain ⟨lab,level,sign⟩ := prop _ me cr
    exact ⟨⟨lab,level⟩,sign⟩
  have ok : z = (L.minor t.A).det := exits.partition.symm.trans (face_det b _)
  exact ⟨exits,ok,by rw [ok,f.test]⟩

end UMP.HI.PhaseLink
