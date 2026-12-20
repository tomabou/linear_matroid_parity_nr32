import UMP.HIConstructLower
import UMP.HIPivotTests

/-!
# Grow: numerical and storage obligations

In the immediate branch g is the original upper endpoint and the
mate is the sole new slot. The guard supplies both original contacts.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s : State V F} {k i j : ℕ} {u y z : V} {d : Step2 V}

omit [Fintype V] [DecidableEq F] [Field F] in
theorem make_old {mask : V → Bool} (old : (c.make s u y mask).old z) :
    (c.make s u y mask).inside z = mask z := by
  have b : z ≠ c.reserve s.used (!c.base u) := old.1
  have t : z ≠ c.reserve s.used (c.base u) := old.2
  apply Bool.eq_iff_iff.mpr
  simp [make,b,t]

theorem Core.instant_valid (h : c.Core s) (sp : c.Space s) (p : c.Virgin s y)
    (slot : c.model.vl s k i = some u) (hit : c.model.edge s u y = true) :
    (c.make s u y (c.pair y)).Valid c.base s.A := by
  have root := (h.ord.slots _ _ _ slot).1
  obtain ⟨a,b⟩ := p.away (.inl root)
  exact h.valid sp root (edge_iff.mp hit) (by simp [pair,a,b]) (by simp [pair])

theorem Core.grow_op (h : c.Core s) (sp : c.Space s) (p : c.Virgin s y)
    (slot : c.model.vl s k i = some u) (hit : c.model.edge s u y = true) :
    c.model.Numerical s (c.discover s k u y (c.model.edge s u (c.mate y))) c.base s.A
      ((c.model (F := F)).line y) (fun _ z => (c.model (F := F)).line y z) := by
  cases e : c.model.edge s u (c.mate y)
  · exact .stay h.bi (fun _ _ => rfl)
  · have valid := h.instant_valid sp p slot hit
    apply Model.Numerical.immediate valid (fun _ _ => edge_iff)
    · intro q a x hx
      change ((s.vl.assign [c.mate y] c.real (c.discover s k u y true).path).read q a) = _ at hx
      rcases VL.origin hx with old | ⟨_,new,_⟩
      · exact sp.old (.inl (h.ord.slots q a x old).1)
      · rw [List.mem_singleton.mp new]
        exact valid.old_of_adj (edge_iff.mp e).symm
    · intro x hx
      simp [model,interface,discover,instant,State.join,lower,State.pivot,prepare,make] at hx
      simpa [make] using ⟨⟨hx.1.1.1.2,hx.1.1.2⟩,hx.1.2⟩
    · intro x ox ix
      rw [make_old ox] at ix
      exact pair_iff.mp ix

/-- Inputs still awaiting discovery remain in the active pool and
cannot be fresh reserved names. -/
structure Stock (c : Config V) (s : State V F) : Prop where
  waiting : ∀ x ∈ c.input, s.known x = false → s.labeled x = false → x ∈ s.pool
  vacant : ∀ b, c.reserve s.used b ∉ s.pool

theorem Core.grow_pool (h : c.Core s) (sp : c.Space s) (stock : c.Stock s)
    (slot : c.model.vl s k i = some u) (hy : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (hit : c.model.edge s u y = true)
    (ne : c.mate y ≠ y) (flag : Bool) :
    let t := c.discover s k u y flag
    Allocate c.base s.vl s.pool t.vl t.pool := by
  obtain ⟨p,found,_⟩ := h.virgin hy un
  have active := stock.waiting y (List.mem_of_getElem? hy) (p.fresh y (.inl rfl)).1
    (p.fresh y (.inl rfl)).2
  have avail := stock.waiting _ found (p.fresh _ (.inr rfl)).1 (p.fresh _ (.inr rfl)).2
  cases flag
  · refine ⟨.same, [c.mate y],fun z => Path.level c.real ((c.discover s k u y false).path z),
      rfl,?_⟩
    intro x hx
    exact List.mem_singleton.mp hx ▸ avail
  · have valid := h.instant_valid sp p slot hit
    obtain ⟨paths,a⟩ := h.lower_data sp true slot hy un
    have app := a.append (h.grow_read sp p true) un
    have move : Reserve c.base s.vl s.pool ((c.make s u y (c.pair y)).swap s.pool) := by
      exact Reserve.pivot valid app (.inl rfl) active (stock.vacant _)
    refine ⟨move,[c.mate y],fun z => Path.level c.real ((c.discover s k u y true).path z),rfl,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,avail⟩)

end UMP.HI.Config
