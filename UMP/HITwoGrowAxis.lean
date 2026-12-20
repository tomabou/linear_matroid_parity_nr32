import UMP.HITwoGrowOutside
import UMP.HITwoMerge
import UMP.HIPivotWrite

/-!
# Scalar updates directly at the guarded scan

Use one supplied list of current pool names on the predecessor side.
The second entrance comes from the mate in Grow, or the first vertex
of the low arm in Blossom. No scan of all reserved names is necessary.
The lengths count candidates inspected and scalar assignments issued.
-/

namespace UMP.HI
open Finset

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]

def Step2.liveEdits (d : Step2 V) (A : V → V → F) (b : V) (axis : List V) :=
  d.edits A b (axis.filter fun z => !d.inside z && edge A d.g z)

namespace Config
variable [Fintype V] {s : State V F} {c : Config V} {d : Step2 V} {M : V → V → F}
    {m i j k : ℕ} {b u x y g : V} {f : Fork V}

theorem Changes.live_edits (tr : c.Changes c.ChartSource (c.start M) m s)
    (init : c.StageData (c.start M)) (bank : c.Bank)
    (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y)
    (valid : d.Valid c.base s.A) (two : d.Two s.A d.g b) (axis : List V)
    (nd : axis.Nodup)
    (names : axis.toFinset = part c.base (if d.tipRow then 0 else 1) s.pool) :
    Step2.commit s.A (d.liveEdits s.A b axis) = d.after s.A ∧
      (d.liveEdits s.A b axis).length ≤ 3*(axis.length+1) ∧
      axis.length = (part c.base (if d.tipRow then 0 else 1) (c.start M).pool).card := by
  have outside := (tr.outside_pool init bank off ne whole valid).2.2
  have pool := (tr.pool_from_chart bank off ne).2.2
  refine ⟨two.commit valid ?_,?_,?_⟩
  · intro z hz
    have band : d.Band s.A d.g b z d.bud := ⟨.inr hz,.inl rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_,by simp [hz.1,edge_iff,hz.2]⟩
    rw [← List.mem_toFinset,names]
    exact mem_filter.mpr ⟨outside z hz.1 hz.2.symm,by rw [band.side valid]; cases d.tipRow <;> simp⟩
  · rw [Step2.liveEdits,Step2.edits_length]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (List.length_filter_le _ _))
  · rw [← List.toFinset_card_of_nodup nd,names,pool.size]

theorem Changes.grow_edits (tr : c.Changes c.ChartSource (c.start M) m s)
    (init : c.StageData (c.start M)) (bank : c.Bank)
    (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (scan : c.model.Growing c.ChartSource k i j s)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (hit : c.model.edge s u y = true)
    (both : c.model.edge s u (c.mate y) = true) (axis : List V)
    (nd : axis.Nodup) (names : axis.toFinset = part c.base (if c.base u then 0 else 1) s.pool) :
    let d := c.make s u y (c.pair y)
    let edits := d.liveEdits s.A (c.mate y) axis
    Step2.commit s.A edits = (c.discover s k u y (c.model.edge s u (c.mate y))).A ∧
      edits.length ≤ 3*(axis.length+1) ∧
      axis.length = (part c.base (if c.base u then 0 else 1) (c.start M).pool).card := by
  have core := bank.beforeChart.core s scan.good
  have sp := bank.beforeChart.space s scan.good
  have line := (core.virgin inp un).1
  rw [both]
  exact tr.live_edits init bank off ne (core.whole sp (core.pair_whole line))
    (core.instant_valid sp line slot hit) (c.grow_two s u y) axis nd names

theorem Changes.merge_edits (tr : c.Changes c.ChartSource (c.start M) m s)
    (init : c.StageData (c.start M)) (bank : c.Bank)
    (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (scan : c.MergeScan s k x y) (found : s.fork x y = some f)
    (same : f.left = f.right) (first : f.high.head? = some g) (axis : List V)
    (nd : axis.Nodup) (names : axis.toFinset = part c.base (if c.base f.left then 0 else 1) s.pool) :
    let d := c.step s f g
    let edits := d.liveEdits s.A (f.low.head?.getD g) axis
    Step2.commit s.A edits = (c.merge s k x y).A ∧
      edits.length ≤ 3*(axis.length+1) ∧
      axis.length = (part c.base (if c.base f.left then 0 else 1) (c.start M).pool).card := by
  have core := bank.beforeChart.core s scan.step.ready.good
  have sp := bank.beforeChart.space s scan.step.ready.good
  obtain ⟨v,a⟩ := (scan.found bank found).2 same
  cases Option.some.inj (a.first.symm.trans first)
  rw [a.merge found]
  exact tr.live_edits init bank off ne (core.whole sp (fun _ _ e => f.whole s e))
    (a.valid core sp) (scan.two bank found same a.first) axis nd names

end Config
end UMP.HI
