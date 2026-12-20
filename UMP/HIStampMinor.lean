import UMP.HIStampState

/-!
# Normalized minor certificate for a concrete stopped HI state

The filter and the endpoint clock use only the stopped table. The
trace supplies the pivot order, with names ordered as (tip, bud).
No deletion, admissibility or price assertion is required from the
minor selector.
-/

namespace UMP.HI.Config
open Model Model.Frame Frozen Finset

variable {V F : Type} [DecidableEq V] {c : Config V} {t : State V F}
    {E : Finset (V × V)} {k : ℕ} {A : V → V → F} {B : Support V}

def dropPivot (c : Config V) (t : State V F) (k : ℕ) (p : Pivot V) :=
  decide (Frame.Named p ∉ (c.view t).retained k t.dummy)

variable [Field F] [DecidableEq F] [Fintype V]
    {P : State V F → Prop} {ps : List (Pivot V)}

theorem Marked.deletions (st : c.Marked E t) (init : c.Originals E)
    (age : c.Age t k) (clock : (c.frozen t k).Clock (c.view t).time)
    (mem : ∀ p ∈ ps, Frame.Named p ∈ t.dummy) :
    ∀ p ∈ ps.filter (c.dropPivot t k), (c.frozen t k).Removable (c.view t).time p := by
  intro p hp
  obtain ⟨h,d⟩ := List.mem_filter.mp hp
  exact Stamps.removable st (st.reads init age) clock (mem p h) (of_decide_eq_true d)

theorem stopped_minor {n a : ℕ} {L : Frozen.Selection V (Fin n)}
    (law : c.model.Law P) (tr : Frame.Tracking c.view c.model P)
    (ma : c.Maintains P E) (init : c.Originals E)
    (ok : P (c.start A)) (fit : c.model.Fits (c.start A))
    (stop : c.model.rounds k (c.start A) = .done t ∨
      c.model.freeze k (c.start A) = .done t)
    (age : c.Age t k) (supp : c.OnInput t)
    (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B)
    (rev : Pivot.Reverse t.A ps) (mem : ∀ p ∈ ps, Frame.Named p ∈ t.dummy)
    (sel : L.vertices = B.vertices) (count : B.singles.card = 2*a) :
    let D := c.frozen t k
    let xs := ps.filter (c.dropPivot t k)
    let M := Pivot.run t.A xs
    (Pivot.block t.A xs L.row L.col).det = Pivot.factors t.A xs * (L.minor M).det ∧
    ((Pivot.block t.A xs L.row L.col).det ≠ 0 → a * D.d ≤ (B.real.card : ℤ)) ∧
    ((B.real.card : ℤ) = a * D.d →
      (L.minor (D.positivePart.keepTight M)).det = (L.minor M).det ∧
      ∀ σ, L.term M σ ≠ 0 → ∀ H ∈ D.cuts, 0 < D.weight H →
        ∃! e, e ∈ L.edges σ ∧ Cross H e) := by
  have st := ma.stamped init law ok fit stop
  have read : (c.view t).Read c.model t k (c.status t) := read_state age supp
  obtain ⟨clock,edges,_⟩ := tr.inspected law ok fit rfl stop read
  exact Chart.stopped_minor clock (Stamps.labels st (st.reads init age) sub)
    edges (rev.filtered _) (st.deletions init age clock mem) sel count

theorem admissible
    (law : c.model.Law P) (tr : Frame.Tracking c.view c.model P)
    (ma : c.Maintains P E) (init : c.Originals E)
    (ok : P (c.start A)) (fit : c.model.Fits (c.start A))
    (stop : c.model.rounds k (c.start A) = .done t ∨
      c.model.freeze k (c.start A) = .done t)
    (age : c.Age t k) (supp : c.OnInput t)
    (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B)
    (_rev : Pivot.Reverse t.A ps) (mem : ∀ p ∈ ps, Frame.Named p ∈ t.dummy) :
    let D := c.frozen t k
    let M := Pivot.run t.A (ps.filter (c.dropPivot t k))
    D.positivePart.Admissible B ∧ D.positivePart.Feasible M := by
  have st := ma.stamped init law ok fit stop
  have read : (c.view t).Read c.model t k (c.status t) := read_state age supp
  obtain ⟨clock,edges,_⟩ := tr.inspected law ok fit rfl stop read
  exact ⟨(Stamps.labels st (st.reads init age) sub).admissible clock,
    edges.normalized clock (st.deletions init age clock mem)⟩

end UMP.HI.Config
