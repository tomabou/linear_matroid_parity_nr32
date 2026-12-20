import UMP.HITwoGrowChart

/-!
# All contacts crossing an actual pivot mask have live storage

A label without a slot is sealed in its current block. An unlabeled
endpoint of a nonzero contact must be known or on the original input
list. These two facts cover even the contacts incident to the retiring
vertex, before the new bud takes its position.
-/

namespace UMP.HI.Config
open Reverse

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
  {c : Config V} {s : State V F} {u y x z g : V} {k i j m : ℕ}
  {ds : List (Step2 V)} {d : Step2 V} {flag : Bool} {f : Fork V}

omit [DecidableEq V] [DecidableEq F] [Fintype V] in
theorem Facts.pool_cross (facts : c.Facts k s) (inventory : c.Inventory s)
    (cover : s.vl.Cover s.pool) (sep : s.block x ≠ s.block z) (e : Adj s.A x z) :
    x ∈ s.pool := by
  cases l : s.labeled x with
  | true =>
    obtain ⟨p,hp⟩ := (facts.active _ l).resolve_right (fun a => sep (a _ e))
    exact cover p x hp
  | false =>
    have h := (facts.support x z e).resolve_left (by simp [l])
    exact inventory.ready _ h.symm l

omit [DecidableEq V] [DecidableEq F] [Fintype V] in
theorem Facts.pool_outside (facts : c.Facts k s) (inventory : c.Inventory s)
    (cover : s.vl.Cover s.pool)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y)
    (valid : d.Valid c.base s.A) (out : d.inside z = false) (e : Adj s.A z d.g) :
    z ∈ s.pool := by
  apply facts.pool_cross inventory cover _ e
  intro eq
  exact Bool.noConfusion (out.symm.trans ((whole _ _ eq).trans valid.gone))

omit [DecidableEq V] [DecidableEq F] [Fintype V] in
theorem Facts.pivot_pool (facts : c.Facts k s) (inventory : c.Inventory s)
    (cover : s.vl.Cover s.pool)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y)
    (valid : d.Valid c.base s.A) :
    d.c ∈ s.pool ∧ d.g ∈ s.pool ∧
      ∀ z, d.inside z = false → Adj s.A z d.g → z ∈ s.pool := by
  have sep : s.block d.c ≠ s.block d.g := by
    intro h
    exact Bool.noConfusion (valid.pred.symm.trans ((whole _ _ h).trans valid.gone))
  exact ⟨facts.pool_cross inventory cover sep valid.arc,
    facts.pool_cross inventory cover sep.symm valid.arc.symm,
    fun _ => facts.pool_outside inventory cover whole valid⟩

theorem Core.record_grow_pool (h : c.Core s) (sp : c.Space s)
    (facts : c.Facts m s) (inventory : c.Inventory s) (cover : s.vl.Cover s.pool)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (hit : c.model.edge s u y = true)
    (e : (Recorder.actions c).grow s k u y flag ds = d :: ds) :
    d.c ∈ s.pool ∧ d.g ∈ s.pool ∧
      ∀ z, d.inside z = false → Adj s.A z d.g → z ∈ s.pool := by
  apply facts.pivot_pool inventory cover _ (h.record_grow_two sp slot inp un hit e).1
  cases flag with
  | false => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self ds.length) (congrArg List.length e))
  | true =>
    have eq : c.make s u y (c.pair y) = d := (List.cons.inj e).1
    subst d
    exact h.whole sp (h.pair_whole (h.virgin inp un).1)

theorem NewArm.pivot_pool (a : c.NewArm s f g) (h : c.Core s) (sp : c.Space s)
    (facts : c.Facts m s) (inventory : c.Inventory s) (cover : s.vl.Cover s.pool) :
    let d := c.step s f g
    d.c ∈ s.pool ∧ d.g ∈ s.pool ∧
      ∀ z, d.inside z = false → Adj s.A z d.g → z ∈ s.pool :=
  facts.pivot_pool inventory cover (h.whole sp (fun _ _ e => f.whole s e)) (a.valid h sp)

theorem Changes.outside_pool {M : V → V → F}
    (tr : c.Changes c.ChartSource (c.start M) m s) (init : c.StageData (c.start M))
    (bank : c.Bank) (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y)
    (valid : d.Valid c.base s.A) :
    d.c ∈ s.pool ∧ d.g ∈ s.pool ∧
      ∀ z, d.inside z = false → Adj s.A z d.g → z ∈ s.pool := by
  obtain ⟨inv,cover,_⟩ := tr.pool_from_chart bank off ne
  obtain ⟨_,_,_,_,facts,_⟩ := init.trace bank tr
  exact facts.pivot_pool inv cover whole valid

end UMP.HI.Config
