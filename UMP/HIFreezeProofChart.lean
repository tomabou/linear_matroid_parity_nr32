import UMP.HIFreezeProofScan
import UMP.HIStampStop

/-!
# The stopped clock and labels on the contact table

The upper scan may have merged blocks since the previous round boundary.
Carry the clock audit, support, and endpoint stamps together through all
such mutations, retaining the actual contact state.
-/

namespace UMP.HI.Config.SearchTree
open Model Model.Frame Frozen Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {t : State V F} {k j : ℕ} {x y : V} {E : Finset (V × V)}
    {P : State V F → Prop} {A : V → V → F}
    (a : c.SearchTree P) (p : c.Names P E)
    (init : P (c.start A)) (supp : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input)
    (hit : c.before A k = .hit t j x y)
include a p init supp hit

theorem hitAudit :
    c.model.Grown P j t ∧ (c.Facts j t ∧ Frame.Audit c.view j t ∧ c.Marked E t) ∧
      c.model.ContactCursor t j x y := by
  let I := fun j (s : State V F) => c.Facts j s ∧ Frame.Audit c.view j s ∧ c.Marked E s
  have base : I 0 (c.start A) :=
    ⟨⟨input_start supp,age_start _,.start _ _,.start _ _⟩,.start rfl,p.lines.toOriginals.start A⟩
  refine a.inv.paths.updates.law.hitIndexed init (a.fit init) (I := I) base
    (fun _ _ h => ⟨h.1.next,h.2.1.next,h.2.2⟩) ?_ hit
  intro i r u step current
  obtain ⟨facts,move⟩ := a.transition step current.1
  exact ⟨facts,current.2.1.update (a.sound step.ready.good current.1) step move,
    a.stamp_move p step current.1 current.2.2⟩

theorem hitFrozen :
    let D := c.frozen t j
    D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A ∧
      c.Marked E t ∧ c.Facts j t := by
  obtain ⟨g,⟨facts,audit,st⟩,_⟩ := a.hitAudit p init supp hit
  have ready : c.model.Ready P j t :=
    ⟨g.good,g.fits,g.edge,fun _ _ _ h => (Nat.le_succ _).trans (g.free _ _ _ h)⟩
  have clock := audit.clock.clock (c.status t)
  have ext := Frame.extract (view := c.view) (a.sound ready.good facts)
    (read_state facts.age facts.support)
  have ins := ext.inspected clock.laminar ready audit.log
  exact ⟨clock,ins,ins.feasible clock,st,facts⟩

end UMP.HI.Config.SearchTree
