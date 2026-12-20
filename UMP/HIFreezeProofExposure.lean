import UMP.HIFreezeProofEdges
import UMP.FrozenExposure
import UMP.HIContactGrade

/-!
# The exit height and matrix side are independent of the nonzero term

Every directed matching on the returned footprint can be used, including
one built directly from paths without choosing row and column indices.
The signed excess of rows over columns in a positive cut gives the side
of the outgoing vertex, while the number of selected real pairs in the
cut gives its height relative to the distinguished tip.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Finset Frozen

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_cut_profile (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := (c.frozen t j).positivePart
    ∃ B : Support (Vertex n r (N+1)), B.vertices = footprint t x y ∧ B.dummy = t.dummy ∧
      B.real.card = 2*j+1 ∧
      ∀ H ∈ D.cuts, ∃ p ∈ t.dummy, p.1 ∈ H ∧ p.2 ∉ H ∧
        ∀ M, Matches (footprint t x y) M → (∀ e ∈ M, t.A e.1 e.2 ≠ 0) →
          (∃! e, e ∈ M ∧ Cross H e) ∧
          ∀ e ∈ M, Cross H e →
            t.labeled (exposed H e) = true ∧
            c.height t (exposed H e) = c.height t p.1 + (interior H B.real).card ∧
            Chart.excess c.base (footprint t x y) H =
              (if c.base (exposed H e) then 1 else -1) := by
  intro c D
  obtain ⟨B,sel,sing,real,dummy,labels,adm⟩ := hit_support hs bound hit
  obtain ⟨clock,_,_,feas,_⟩ := hit_full hs bound hit
  have facts := (hit_frozen_input hs bound hit).2.2.2.2
  have lam : D.Laminar := fun H h K g =>
    clock.laminar H (mem_filter.mp h).1 K (mem_filter.mp g).1
  refine ⟨B,sel,dummy,real,?_⟩
  intro H hH
  obtain ⟨old,pos⟩ := mem_filter.mp hH
  obtain ⟨p,hp,hl,hr,_⟩ := labels.tip H old pos
  have px : Cross H p := fun h => hr (h.mp hl)
  refine ⟨p,dummy ▸ hp,hl,hr,?_⟩
  intro M hm nz
  have mat : Matches B.vertices M := sel.symm ▸ hm
  have tight := (adm.bound_and_equality (s := 1) mat sing
    (fun e he => feas _ _ (nz e he))).2.mp
    (by change (B.real.card : ℤ) = 1 * (2*(j:ℤ)+1); omega)
  refine ⟨tight.unique_crossing hH,?_⟩
  intro e he hx
  have bi (q) (hq : q ∈ M) : c.base q.1 = true ∧ c.base q.2 = false :=
    (outer_data hs bound hit).core.bi _ _ (nz q hq)
  have side := tight.excess_eq hm bi hH he hx
  have lev := adm.exposure mat tight lam hH he hx hp px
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

end UMP.HI.Reverse
