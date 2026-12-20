import UMP.HITwoGrow
import UMP.HIStageClosure
import UMP.HIStock
import UMP.HIRecordSteps

/-!
# The live numerical pool on guarded chart prefixes

Recover the pool invariant directly from the mutation prefix. No terminal
hit or assumption about memory on unreachable vertices is needed.
-/

namespace UMP.HI.Config
open Reverse

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
  {c : Config V} {s : State V F} {u y : V} {k i j m : ℕ}
  {ds : List (Step2 V)} {d : Step2 V} {flag : Bool} {A : V → V → F}

theorem Core.record_grow_two (h : c.Core s) (sp : c.Space s)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (hit : c.model.edge s u y = true)
    (e : (Recorder.actions c).grow s k u y flag ds = d :: ds) :
    d.Valid c.base s.A ∧ ∃ l, d.Two s.A d.g l := by
  cases flag with
  | false => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self ds.length) (congrArg List.length e))
  | true =>
    have eq : c.make s u y (c.pair y) = d := (List.cons.inj e).1
    subst d
    exact ⟨h.instant_valid sp (h.virgin inp un).1 slot hit,_,c.grow_two s u y⟩

theorem Changes.pool_from_chart (tr : c.Changes c.ChartSource (c.start A) m s)
    (bank : c.Bank)
    (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) :
    c.Inventory s ∧ s.vl.Cover s.pool ∧ Pool c.base (c.start A).pool s.pool := by
  have pre := bank.beforeChart (F := F)
  induction tr with
  | refl =>
    refine ⟨.start _ _,?_,.start⟩
    intro p x hx
    by_cases hp : p = 0
    · simp [start,VL.init,hp] at hx
      simp [start,hx]
    · simp [start,VL.init,hp] at hx
  | next _ step ih =>
    have h := pre.core _ step.ready.good
    have sp := pre.space _ step.ready.good
    have stock := ih.1.stock sp off
    cases step with
    | grow scan _ _ slot inp un hit =>
      have hy := List.mem_of_getElem? inp
      exact ⟨ih.1.discover hy (h.virgin inp un).2.1 _,
        (h.grow_pool sp stock slot inp un hit (ne _ hy) _).spec ih.2⟩
    | blossom scan kh hh hi hj high low hit sep same =>
      have geom := pre.shape scan kh hh hi hj high low hit sep same
      exact ⟨ih.1.merge,(geom.alloc h sp stock ih.1.pool).spec ih.2⟩

end UMP.HI.Config
