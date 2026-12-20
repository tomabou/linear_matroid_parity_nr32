import UMP.HIReadArm
import UMP.HIConstructBridge

/-!
# The executable HI stop before Grow(k)

Only the tree/arm geometry and its invariant are left to the
caller. The cut log, validity of the status table, slot availability,
age inequalities and the entire feasible clock are derived by
induction over the actual guarded mutations of the program.
-/

namespace UMP.HI.Config

open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y : V}
  {P : State V F → Prop} {A : V → V → F}

/-- Actual run, in the order of §2.1, with no lower pass at level k. -/
def before (c : Config V) (A : V → V → F) (k : ℕ) :=
  c.model.rounds k (c.start A)

/-- Old-state hypotheses only. The last field is closure of the chosen
tree representation invariant under the two concrete updates. -/
structure SearchTree (c : Config V) (P : State V F → Prop) : Prop where
  table : ∀ s, P s → c.Local s
  quiet : ∀ s, P s → ∀ z, s.retired z = true → s.labeled z = true
  inv : c.Invariant P
  inheritBud : ∀ ⦃s x y f⦄, P s → s.fork x y = some f → c.Route s x y f →
    f.left ≠ f.right → Inherit s f

namespace SearchTree

variable (a : c.SearchTree P)
include a

theorem raised (scan : c.model.Inspecting P k h i j s)
    (kh : k < h) (hh : h ≤ 2*k+1) (hi : i < (c.model (F := F)).width) (hj : j < (c.model (F := F)).width)
    (xSlot : c.model.vl s h i = some x) (ySlot : c.model.vl s (2*k+1-h) j = some y)
    (hit : c.model.edge s x y = true) (sep : c.model.separate s x y = true)
    (same : c.model.sameRoot s x y = true) :
    let t := c.merge s k x y
    (∃ w f, c.Raised s t w k h x y f) ∧
      (c.Facts k s → c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t)) := by
  have core := a.table s scan.good
  have ret := a.quiet s scan.good
  have sp := a.inv.space _ scan.good
  obtain ⟨f,eq,route,choice⟩ := (a.inv.shape scan kh hh hi hj xSlot ySlot hit sep same).found
  have ne : s.block x ≠ s.block y := by simpa [model,interface] using sep
  have sameBlock := (s.fork_spec eq).1
  by_cases diff : f.left ≠ f.right
  · have inheritBud := a.inheritBud scan.good eq route diff
    rw [reuse_eq diff eq]
    exact ⟨⟨s,f,core.toCore.reuse route sameBlock diff xSlot ySlot⟩,
      fun facts => core.reuse facts ret route inheritBud sameBlock hh xSlot ySlot ne⟩
  · obtain ⟨g,new⟩ := choice (not_not.mp diff)
    rw [new.merge eq]
    exact ⟨⟨_,f,new.raised core.toCore sp route xSlot ySlot hit⟩,
      fun facts => new.advance core sp route facts ret hh xSlot ySlot⟩

theorem transition (step : c.model.Mutation P s k t) (facts : c.Facts k s) :
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
  have sp := a.inv.space _ step.ready.good
  cases step with
  | grow scan _ _ slot inp un e =>
    exact (a.table _ scan.good).grow sp facts slot inp un e
  | blossom scan kh hh hi hj high low e sep same =>
    exact (a.raised scan kh hh hi hj high low e sep same).2 facts

theorem sound (ok : P s) (facts : c.Facts k s) : (c.view s).Sound c.model s :=
  Config.sound (a.table _ ok).ord (a.table _ ok).bi facts.blocks facts.active

theorem fit (ok : P s) : c.model.Fits s := by
  have core := a.table _ ok
  exact (Bins.of_table (m := c.model) (t := s) rfl core.good le_rfl
    (fun _ _ h => (List.getElem?_eq_some_iff.mp h).choose)).fits core.bi (fun _ _ => edge_iff)

theorem audit (init : P (c.start A))
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input) (k : ℕ) :
    Ensures (fun t => c.model.Ready P k t ∧ c.Facts k t ∧ Frame.Audit c.view k t)
      (c.model.Hit P) (c.before A k) := by
  let I := fun j (t : State V F) => c.Facts j t ∧ Frame.Audit c.view j t
  have base : I 0 (c.start A) :=
    ⟨⟨input_start support,age_start _,.start _ _,.start _ _⟩,.start rfl⟩
  apply a.inv.paths.updates.law.indexed init (a.fit init) (I := I) base
    (fun _ _ h => ⟨h.1.next,h.2.next⟩)
  intro j r t step current
  obtain ⟨facts,move⟩ := a.transition step current.1
  exact ⟨facts,current.2.update (a.sound step.ready.good current.1) step move⟩

theorem stop (init : P (c.start A))
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (endRun : c.before A k = .done t) :
    c.model.Ready P k t ∧ c.Facts k t ∧ Frame.Audit c.view k t := by
  have r := a.audit init support k
  rw [endRun] at r
  exact r

theorem read (init : P (c.start A))
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (endRun : c.before A k = .done t) :
    (c.view t).Read c.model t k (c.status t) := by
  have facts := (a.stop init support endRun).2.1
  exact read_state facts.age facts.support

theorem feasible (init : P (c.start A))
    (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (endRun : c.before A k = .done t) :
    let D := c.frozen t k
    D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A := by
  obtain ⟨ready,facts,audit⟩ := a.stop init support endRun
  have clock := audit.clock.clock (c.status t)
  have ext := Frame.extract (view := c.view) (a.sound ready.good facts)
    (a.read init support endRun)
  have ins := ext.inspected clock.laminar ready audit.log
  exact ⟨clock,ins,ins.feasible clock⟩

end SearchTree
end UMP.HI.Config
