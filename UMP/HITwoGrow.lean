import UMP.HIPivotSparse
import UMP.HIConstructGrow

/-!
# Immediate insertions affect only the new bud and the surviving mate

On the old vertices the executable mask is the discovered pair. The
retiring endpoint has no position in the new pool. The write bound
therefore uses two lines, even when both old contacts are nonzero.
-/

namespace UMP.HI
open Finset

variable {V F : Type} [DecidableEq V]

theorem Config.grow_two [Field F] (c : Config V) (s : State V F) (u y : V) :
    (c.make s u y (c.pair y)).Two s.A y (c.mate y) := by
  apply Step2.Two.immediate
  intro x old inside
  rw [Config.make_old old] at inside
  simpa [Config.pair] using inside

/-- Only the bud and the second entrance have to be visited. -/
theorem Step2.writes_card_g (d : Step2 V) (base : V → Bool) (u : Finset V) (b : V) :
    (d.writes base (d.swap u) d.g b).card ≤
      2 * (if d.tipRow then (part base 0 (d.swap u)).card
        else (part base 1 (d.swap u)).card) := by
  have sub : d.targets (d.swap u) d.g b ⊆ ({d.bud,b} : Finset V) := by
    intro x hx
    obtain ⟨h,k⟩ := mem_inter.mp hx
    rcases mem_insert.mp h with rfl|h
    · exact mem_insert_self _ _
    rcases mem_insert.mp h with eq|e
    · rcases mem_insert.mp k with e|e
      · exact mem_insert.mpr (.inl e)
      · exact False.elim ((mem_erase.mp e).1 eq)
    · exact mem_insert_of_mem e
  have cap : (d.targets (d.swap u) d.g b).card ≤ 2 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  unfold writes
  split
  · rw [card_product,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ cap
  · rw [card_product]
    exact Nat.mul_le_mul_right _ cap

namespace Config
variable [Field F] [DecidableEq F] [Fintype V]
  {c : Config V} {s : State V F} {u y : V} {k i j : ℕ}

/-- Replace just the changed lines in the smaller live table. The old
storage may contain arbitrary values at inactive addresses. -/
theorem Core.grow_writes (h : c.Core s) (sp : c.Space s)
    (stock : c.Stock s) (cover : s.vl.Cover s.pool)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (hit : c.model.edge s u y = true)
    (both : c.model.edge s u (c.mate y) = true) :
    let t := c.discover s k u y (c.model.edge s u (c.mate y))
    let d := c.make s u y (c.pair y)
    d.Valid c.base s.A ∧ d.Two s.A y (c.mate y) ∧
      t.pool = d.swap s.pool ∧ t.A = d.after s.A ∧
      (d.writes c.base t.pool y (c.mate y)).card ≤
        2 * (if d.tipRow then (part c.base 0 s.pool).card else (part c.base 1 s.pool).card) ∧
      ∀ (B : V → V → F), (∀ x ∈ s.pool, ∀ z ∈ s.pool, B x z = s.A x z) →
        ∀ x ∈ t.pool, ∀ z ∈ t.pool,
          d.patch c.base t.pool y (c.mate y) (Step2.restricted s.pool B) x z = t.A x z := by
  rw [both]
  intro t d
  have line := (h.virgin inp un).1
  have valid := h.instant_valid sp line slot hit
  have two := c.grow_two s u y
  have root : d.c ∈ s.pool := cover _ _ (VL.member slot)
  have active : d.g ∈ s.pool :=
    stock.waiting y (List.mem_of_getElem? inp) (line.fresh y (.inl rfl)).1 (line.fresh y (.inl rfl)).2
  have fresh : d.bud ∉ s.pool := stock.vacant _
  have side : c.base d.bud = c.base d.g := valid.sideB.trans valid.sideG.symm
  refine ⟨valid,two,rfl,rfl,?_,?_⟩
  · have cap := d.writes_card_g c.base s.pool (c.mate y)
    rw [Step2.swap_card side active fresh,Step2.swap_card side active fresh] at cap
    exact cap
  · intro B stored x hx z hz
    exact two.active valid root active fresh (stock.vacant _) stored hx hz

end Config
end UMP.HI
