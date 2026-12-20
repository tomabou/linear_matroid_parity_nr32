import UMP.HIReverseSlice

/-!
# Exact exchange minors in the concrete stopped chart

For each successful stop the theorem supplies one elimination order
before the exchange is chosen. The actual positive-cut test chooses
which mandatory pairs survive. Every exchange from the initial basis
uses those same positions. At equality the remaining determinant can
be tested on tight contacts, with one crossing of each positive cut.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment Model Finset

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {n r k : ℕ} {E : Origin n r → V} {M : V → V → F} {A : PairMatrix F r n}
    {s t : UMP.Selection n} {Z W : Finset (Fin r)} {h : Completed A s Z}
    {c : Config V} {z : State V F} {ps : List (Pivot V)} {P : State V F → Prop}

def reduced (c : Config V) (z : State V F) (k : ℕ) (ps : List (Pivot V)) :=
  Pivot.run z.A (ps.filter (c.dropPivot z k))

omit [DecidableEq F] [Fintype V] in
/-- The zero pattern of the mandatory block need not be certified by
the caller. Both the block and its row-to-column convention are fixed
by the state trace. -/
theorem Log.realizes (tr : Log (Set.range E) M z ps) (init : Starts h E M)
    (c : Config V) (k : ℕ) :
    Realizes h (side (survivors c z k ps))
      (chart E (survivors c z k ps) (reduced c z k ps)) :=
  realizes_normalized tr.built init (c.dropPivot z k)

omit [DecidableEq V] [DecidableEq F] [Fintype V] in
theorem named_exchange (B : V → V → F) (he : Function.Injective (names E ps))
    (hr : Realizes h (side ps) (chart E ps B)) (hw : W ⊆ Z)
    (a : ↥(removed s t Z W) ≃ Fresh s t) :
    ((place he (Dictionary.view a (side ps))).minor B).det ≠ 0 ↔ Completed A t W :=
  hr.exchange_iff a hw

/-- Observations for a single exchange. The equalities concern the
ambient matrix and its actual indices, with no renumbering of the cuts. -/
def Exact (A : PairMatrix F r n) (s t : UMP.Selection n) (Z W : Finset (Fin r))
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : Chart V) (B : V → V → F)
    (L : Frozen.Selection V ι) : Prop :=
  ((L.minor B).det ≠ 0 ↔ Completed A t W) ∧
    ∀ q : ℕ, (Z \ W).card = 2*q →
      (Completed A t W → q * D.d ≤ (distance s t : ℤ)) ∧
      ((distance s t : ℤ) = q * D.d →
        (L.minor (D.keepTight B)).det = (L.minor B).det ∧
        ((L.minor (D.keepTight B)).det ≠ 0 ↔ Completed A t W) ∧
        ∀ σ, L.term B σ ≠ 0 → ∀ H ∈ D.cuts,
          ∃! e, e ∈ L.edges σ ∧ Cross H e)

omit [DecidableEq F] in
theorem exact_of_labels {B : V → V → F} {D : Chart V}
    (a : ↥(removed s t Z W) ≃ Fresh s t) (hw : W ⊆ Z)
    (he : Function.Injective (names E ps))
    (hr : Realizes h (side ps) (chart E ps B))
    (ha : D.Admissible (chosen a E ps)) (hf : D.Feasible B) :
    Exact A s t Z W D B (place he (Dictionary.view a (side ps))) := by
  let L := place he (Dictionary.view a (side ps))
  have iffdet := named_exchange B he hr hw a
  obtain ⟨sing,real⟩ := chosen_counts a he
  have hv := chosen_vertices a he
  refine ⟨iffdet,?_⟩
  intro q hq
  have hs := sing.trans hq
  constructor
  · intro done
    rw [← real]
    exact ha.det_bound hf hv hs (iffdet.mpr done)
  · intro hd
    have len : ((chosen a E ps).real.card : ℤ) = q * D.d := by rw [real,hd]
    have eq := ha.det_keepTight hf hv hs len
    refine ⟨eq,by rw [eq]; exact iffdet,?_⟩
    intro σ hσ H hH
    exact ((ha.term_equality hf hv hs hσ).2.mp len).unique_crossing hH

/-- A single trace for the stopped search supplies the ordinary and
tight exchange tests simultaneously, for every cumulative minor. -/
theorem stopped (layout : Layout c E Z) (init : Starts h E M)
    (rules : Rules c P (Set.range E)) (law : c.model.Law P)
    (tr : Frame.Tracking c.view c.model P) (ma : c.Maintains P (originals E))
    (ok : P (c.start M)) (fit : c.model.Fits (c.start M))
    (stop : c.model.rounds k (c.start M) = .done z ∨ c.model.freeze k (c.start M) = .done z)
    (age : c.Age z k) (supp : c.OnInput z) :
    ∃ ps : List (Pivot V), z.used = ps.length ∧ z.dummy = pairs ps ∧ Pivot.Reverse z.A ps ∧
      let qs := survivors c z k ps
      let B := reduced c z k ps
      pairs qs = (c.view z).retained k z.dummy ∧
      Pivot.Reverse B qs ∧ Realizes h (side qs) (chart E qs B) ∧
      ∃ he : Function.Injective (names E qs),
        ∀ t W, W ⊆ Z → ∀ a : ↥(removed s t Z W) ≃ Fresh s t,
          Exact A s t Z W (c.frozen z k).positivePart B
            (place he (Dictionary.view a (side qs))) := by
  obtain ⟨ps,log⟩ := rules.stopped law ok fit stop
  have hr := log.realizes init c k
  have he := log.chain.names_injective layout.inj (c.dropPivot z k)
  refine ⟨ps,log.used,log.stored,log.built.reverse,retained log.stored,
    log.built.reverse.remaining _,hr,he,?_⟩
  intro t W hw a
  obtain ⟨ha,hf⟩ := Config.admissible law tr ma layout.input ok fit stop age supp
    (log.slice a layout k) log.built.reverse log.mem
  exact exact_of_labels _ hw he hr ha hf

end UMP.HI.Reverse
