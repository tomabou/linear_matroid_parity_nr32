import UMP.HIStampActions
import UMP.HIReadStop
import UMP.HIStampMinor

/-!
# Endpoint certification for the stopped concrete search

The input consists of paired real names and roots. On a nontrivial
block used as an inherited entrance the stored tip and bud must still
name a dummy pair. No frozen endpoint label or statement about a
previous cut is required as a precondition.
-/

namespace UMP.HI.Config
open Model Model.Frame Frozen Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k : ℕ} {E : Finset (V × V)}
    {P : State V F → Prop} {A : V → V → F} {B : Support V} {ps : List (Pivot V)}

structure Names (c : Config V) (P : State V F → Prop) (E : Finset (V × V)) : Prop where
  lines : c.Lines E
  links : ∀ s, P s → c.Connected s E
  bud : ∀ ⦃s x y f⦄, P s → s.fork x y = some f → c.Route s x y f →
    f.left ≠ f.right → (s.tip f.left,s.bud f.left) ∈ s.dummy
  disjoint : ∀ s, P s → ∀ e ∈ E, ∀ q ∈ s.dummy, e.1 ≠ q.2 ∧ e.2 ≠ q.2
  unique : ∀ s, P s → ∀ q ∈ s.dummy, q.1 ≠ q.2 ∧
    ∀ p ∈ s.dummy, p ≠ q → p.1 ≠ q.2 ∧ p.2 ≠ q.2

namespace SearchTree
variable (a : c.SearchTree P) (p : c.Names P E)
include a p

theorem stamp_move (step : c.model.Mutation P s k t) (facts : c.Facts k s)
    (st : c.Marked E s) : c.Marked E t := by
  have core := a.table _ step.ready.good
  have links := p.links _ step.ready.good
  have sp := a.inv.space _ step.ready.good
  have move : c.StampStep E s k t := by
    cases step with
    | grow scan _ _ slot inp un edge =>
      exact p.lines.grow st links core sp facts.blocks slot inp un edge
    | @blossom h i j x y scan kh hh hi hj high low hit sep same =>
      obtain ⟨f,eq,r,branch⟩ := (a.inv.shape scan kh hh hi hj high low hit sep same).found
      change c.StampStep E s k (c.merge s k x y)
      by_cases diff : f.left ≠ f.right
      · have ih := a.inheritBud scan.good eq r diff
        have mem := p.bud scan.good eq r diff
        have uniq := p.unique _ scan.good _ mem
        have tip : f.inside s (s.tip f.left) = true := by
          rw [f.whole s (links.dummy _ mem)]
          exact (ih.register c k x y).inside
        have shared : Shared s E f := ⟨mem,uniq.1,tip,
          fun e he => p.disjoint _ scan.good e he _ mem,uniq.2⟩
        rw [reuse_eq diff eq]
        exact stamp_reuse core links facts r ih shared (s.fork_spec eq).1 hh high low
          (by simpa [model,interface] using sep)
      · obtain ⟨g,new⟩ := branch (not_not.mp diff)
        rw [new.merge eq]
        exact p.lines.inserted st links core sp facts r new (a.quiet _ scan.good) hh high low
  obtain ⟨_,u⟩ := move
  exact Stamps.update st u

variable (init : P (c.start A)) (supp : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (stop : c.before A k = .done t)
include init supp stop

theorem stamped : c.Marked E t := by
  let I := fun j (s : State V F) => c.Facts j s ∧ c.Marked E s
  have base : I 0 (c.start A) :=
    ⟨⟨input_start supp,age_start _,.start _ _,.start _ _⟩,p.lines.toOriginals.start A⟩
  have h := a.inv.paths.updates.law.indexed init (a.fit init) (I := I) base
    (fun _ _ h => ⟨h.1.next,h.2⟩)
    (fun _ _ _ step current => ⟨(a.transition step current.1).1,
      a.stamp_move p step current.1 current.2⟩) k
  change c.model.rounds k (c.start A) = .done t at stop
  rw [stop] at h
  exact h.2.2

theorem labels (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B) :
    (c.frozen t k).Labels (c.view t).time B := by
  have st := a.stamped p init supp stop
  exact Stamps.labels st (st.reads p.lines.toOriginals (a.stop init supp stop).2.1.age) sub

theorem deletions (mem : ∀ q ∈ ps, Frame.Named q ∈ t.dummy) :
    ∀ q ∈ ps.filter (c.dropPivot t k), (c.frozen t k).Removable (c.view t).time q :=
  (a.stamped p init supp stop).deletions p.lines.toOriginals
    (a.stop init supp stop).2.1.age (a.feasible init supp stop).1 mem

theorem admissible (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B)
    (mem : ∀ q ∈ ps, Frame.Named q ∈ t.dummy) :
    let D := c.frozen t k
    let M := Pivot.run t.A (ps.filter (c.dropPivot t k))
    D.positivePart.Admissible B ∧ D.positivePart.Feasible M := by
  obtain ⟨clock,edges,_⟩ := a.feasible init supp stop
  exact ⟨(a.labels p init supp stop sub).admissible clock,
    edges.normalized clock (a.deletions p init supp stop mem)⟩

theorem stopped_minor {n b : ℕ} {L : Frozen.Selection V (Fin n)}
    (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B)
    (rev : Pivot.Reverse t.A ps) (mem : ∀ q ∈ ps, Frame.Named q ∈ t.dummy)
    (sel : L.vertices = B.vertices) (count : B.singles.card = 2*b) :
    let D := c.frozen t k
    let xs := ps.filter (c.dropPivot t k)
    let M := Pivot.run t.A xs
    (Pivot.block t.A xs L.row L.col).det = Pivot.factors t.A xs * (L.minor M).det ∧
    ((Pivot.block t.A xs L.row L.col).det ≠ 0 → b * D.d ≤ (B.real.card : ℤ)) ∧
    ((B.real.card : ℤ) = b * D.d →
      (L.minor (D.positivePart.keepTight M)).det = (L.minor M).det ∧
      ∀ σ, L.term M σ ≠ 0 → ∀ H ∈ D.cuts, 0 < D.weight H →
        ∃! e, e ∈ L.edges σ ∧ Cross H e) := by
  obtain ⟨clock,edges,_⟩ := a.feasible init supp stop
  exact Chart.stopped_minor clock (a.labels p init supp stop sub)
    edges (rev.filtered _) (a.deletions p init supp stop mem) sel count

end SearchTree
end UMP.HI.Config
