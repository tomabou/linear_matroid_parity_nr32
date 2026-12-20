import UMP.HIConstructGeometry

/-! # Active pool and VL bounds for the pre-Grow pause -/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k : ℕ} {A : V → V → F} {P : State V F → Prop}

theorem Invariant.allocates (a : c.Invariant P)
    (stock : ∀ s, P s → c.Stock s) (pool : ∀ s, P s → PendingPool s)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (step : c.model.Mutation P s k t) :
    Allocate c.base s.vl s.pool t.vl t.pool := by
  have ok := step.ready.good
  have core := a.core _ ok
  cases step with
  | grow scan _ _ slot inp un hit =>
    exact core.grow_pool (a.space _ ok) (stock _ ok) slot inp un hit
      (ne _ (List.mem_of_getElem? inp)) _
  | blossom scan kh hh hi hj high low hit sep same =>
    exact (a.shape scan kh hh hi hj high low hit sep same).alloc core (a.space _ ok)
      (stock _ ok) (pool _ ok)

theorem Invariant.allocated (a : c.Invariant P) (ok : P (c.start A)) (k : ℕ)
    (stock : ∀ s, P s → c.Stock s) (pool : ∀ s, P s → PendingPool s)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) :
    let t := (c.model.rounds k (c.start A)).state
    t.vl.Cover t.pool ∧ Pool c.base (c.start A).pool t.pool ∧ t.vl.Good c.base := by
  let R := fun s : State V F => s.vl.Cover s.pool ∧ Pool c.base (c.start A).pool s.pool
  have initial : R (c.start A) := by
    refine ⟨?_,.start⟩
    intro p x hx
    by_cases hp : p = 0
    · simp [start,VL.init,hp] at hx
      simp [start,hx]
    · simp [start,VL.init,hp] at hx
  have law : c.model.Law (fun z => P z ∧ R z) :=
    a.paths.updates.law.strengthen fun step h => (a.allocates stock pool ne step).spec h
  have startCore := a.core _ ok
  have read := startCore.readout (t := c.start A) (fun _ h => h) (fun _ _ h => h)
  have fit := (Model.Bins.of_table read.read startCore.good a.paths.width read.input).fits
    startCore.bi read.old
  have result := law.rounds_spec ⟨ok,initial⟩ fit k
  have finish : ∀ t, P t ∧ R t →
      t.vl.Cover t.pool ∧ Pool c.base (c.start A).pool t.pool ∧ t.vl.Good c.base :=
    fun t h => ⟨h.2.1,h.2.2,(a.core t h.1).good⟩
  cases endRun : c.model.rounds k (c.start A) with
  | done t =>
    rw [endRun] at result
    exact finish _ result.good
  | hit t l x y =>
    rw [endRun] at result
    exact finish _ result.1

end UMP.HI.Config
