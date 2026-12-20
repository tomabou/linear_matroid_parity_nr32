import UMP.HIMergeJoin

/-! # Recover the postcondition even at the last mutation of a history -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {A : V → V → F}

theorem chart_after_step (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s)
    (step : c.model.Mutation c.ChartSource s k t) : c.ChartSource t := by
  have pre := bank.beforeChart (F := F)
  have ok := step.ready.good
  have p := ok.2.2.1
  have first := ((init.trace bank tr).next pre step p ok.1.1.places).2
  have supply := ok.2.1
  have core := pre.core _ ok
  refine ⟨⟨pre.labels bank ne inv step p ok.1.1,first,
    pre.blockOrder ne step p ok.2.2.2 ok.1.2.2⟩,?_,pre.forest ne step p,
    pre.origins ne step p ok.2.2.2⟩
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact (supply.grow bank core slot inp un edge (ne _ (List.mem_of_getElem? inp)) _).1
  | blossom scan kh hh hi hj high low edge sep same =>
    exact (supply.blossom bank core
      (pre.shape scan kh hh hi hj high low edge sep same) high edge sep _).1

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem input_stage (hs : Independent A s) (N : ℕ) :
    (setup s (Blocks.active A s) N).StageData
      ((setup s (Blocks.active A s) N).start (chartAt A s N)) := by
  have start : (setup s (Blocks.active A s) N).Seed (chartAt A s N) :=
    seed (Blocks.table A s)
  apply start.stage
  obtain ⟨d,_⟩ := Certified.table_spec hs
  rw [chartAt_eq d]
  exact support_padded d

end UMP.HI.Reverse
