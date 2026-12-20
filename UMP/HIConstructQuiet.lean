import UMP.HIConstructRetire
import UMP.HIReadStop

/-!
# Eliminate the retirement invariant from the stop hypotheses

The concrete callbacks themselves guarantee that all retired vertices
are labeled. The caller does not need to put this assertion in P.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {P : State V F → Prop} {c : Config V}

theorem Invariant.withQuiet (a : c.Invariant P) :
    c.Invariant (fun s => P s ∧ s.Quiet) where
  core s h := a.core s h.1
  space s h := a.space s h.1
  shape := by
    intro s k h i j u v scan
    have g : c.model.Inspecting P k h i j s :=
      ⟨⟨scan.good.1,scan.fits,scan.edge,scan.free⟩,scan.cursor⟩
    exact a.shape g
  safe := by
    intro s k t step
    cases step with
    | grow scan hi hj slot inp un hit =>
      have g : c.model.Growing P k _ _ s :=
        ⟨scan.good.1,scan.fits,scan.edge,scan.free⟩
      exact ⟨a.safe (.grow g hi hj slot inp un hit),quiet_discover scan.good.2 _⟩
    | blossom scan kh hh hi hj high low hit sep same =>
      have g : c.model.Inspecting P k _ _ _ s :=
        ⟨⟨scan.good.1,scan.fits,scan.edge,scan.free⟩,scan.cursor⟩
      exact ⟨a.safe (.blossom g kh hh hi hj high low hit sep same),quiet_merge scan.good.2⟩

theorem Invariant.searchTree (a : c.Invariant P) (localData : ∀ s, P s → c.Local s)
    (bud : ∀ ⦃s x y f⦄, P s → s.fork x y = some f → c.Route s x y f →
      f.left ≠ f.right → Inherit s f) : c.SearchTree (fun s => P s ∧ s.Quiet) :=
  ⟨fun s h => localData s h.1,fun _ h => h.2,a.withQuiet,fun {_ _ _ _} h => bud h.1⟩

end UMP.HI.Config
