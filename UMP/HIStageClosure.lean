import UMP.HIStageTrace

/-! # Discharging SO1 on every guarded history from the input chart -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

/-- These are exactly the source facts in the history, without a history field. -/
def ChartSource (c : Config V) (s : State V F) :=
  c.Context (fun u => c.LabelState u ∧ c.FirstOrder u ∧ c.BlockOrder u) s

theorem Bank.beforeChart (bank : c.Bank) : c.BeforeStep (F := F) c.ChartSource := by
  have core (s : State V F) (h : c.ChartSource s) : c.Core s :=
    h.1.1.core h.2.2.1 h.1.2.1
  apply SearchRules.preOf bank core
  intro s k h i j u v scan kh _ _ _ high low _ sep _ f found
  have a := core _ scan.good
  have order := scan.good.1.2.2
  obtain ⟨p,old⟩ := scan.good.2.2
  obtain ⟨lx,ex⟩ := a.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := a.ord.slots _ _ _ low
  have lt : (c.tree s).level v < (c.tree s).level u := by omega
  apply scan.good.1.1.arms a p old lx ly found
  exact ⟨scan.good.1.1.entry.strict a p old lx ly found (bne_iff_ne.mp sep) lt,
    fun _ arr => order.arrival a p old lx ly found arr,
    fun eq z ins => (order.joint a p old lx ly found eq ins).trans (order.parent z)⟩

theorem StageData.trace (init : c.StageData (c.start A)) (bank : c.Bank) {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : c.StageData s := by
  induction tr with
  | refl => exact init
  | next _ step ih =>
    have h := step.ready.good
    exact (ih.next bank.beforeChart step h.2.2.1 h.1.1.places).1

theorem Seed.rankRules (seed : c.Seed A) (bank : c.Bank)
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input) : c.RankRules A := by
  constructor
  intro s k t step
  have h := step.ready.good
  obtain ⟨m,hist⟩ := h.1.2.2.2
  have data := (seed.stage support).trace bank hist
  have g : c.ChartSource s := ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩
  have transition : c.model.Mutation c.ChartSource s k t := by
    cases step with
    | grow a hi hj hu hv free edge =>
      exact .grow ⟨g,a.fits,a.edge,a.free⟩ hi hj hu hv free edge
    | blossom a kh hh hi hj hu hv edge sep same =>
      exact .blossom ⟨⟨g,a.fits,a.edge,a.free⟩,a.cursor⟩ kh hh hi hj hu hv edge sep same
  exact (data.next bank.beforeChart transition h.2.2.1 h.1.1.places).2

end UMP.HI.Config
