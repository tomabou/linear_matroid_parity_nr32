import UMP.HIStockPool
import UMP.HIStampJoined

/-!
# Deriving storage availability from the actual execution

Strengthen any search-tree invariant with the two pool inclusions.
Only the padded name-space distinction is used to discharge the
freshness requirement. A previously allocated reserve is known and
cannot coincide with a fresh one by Space.free.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} {c : Config V} {s t : State V F}
  {P : State V F → Prop} {k : ℕ}

def stocked (c : Config V) (P : State V F → Prop) (s : State V F) :=
  P s ∧ c.Inventory s

variable [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]

theorem Inventory.mutation (tree : c.SearchTree P)
    (step : c.model.Mutation P s k t) (h : c.Inventory s) : c.Inventory t := by
  cases step with
  | grow scan _ _ _ input un _ =>
    have line := (tree.inv.core s scan.good).virgin input un
    exact h.discover (List.mem_of_getElem? input) line.2.1 _
  | blossom => exact h.merge

theorem forget_stock (step : c.model.Mutation (c.stocked P) s k t) :
    c.model.Mutation P s k t := by
  cases step with
  | grow a hi hj hu hv free edge =>
    exact .grow ⟨a.good.1,a.fits,a.edge,a.free⟩ hi hj hu hv free edge
  | blossom a hk hh hi hj hu hv edge cross same =>
    exact .blossom ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩ hk hh hi hj hu hv edge cross same

theorem SearchTree.stocked (tree : c.SearchTree P) : c.SearchTree (c.stocked P) where
  table s h := tree.table s h.1
  quiet s h := tree.quiet s h.1
  inheritBud _ _ _ _ h := tree.inheritBud h.1
  inv := {
    core := fun s h => tree.inv.core s h.1
    space := fun s h => tree.inv.space s h.1
    shape := fun {_ _ _ _ _ _ _} a => tree.inv.shape ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩
    safe := fun {_ _ _} m => ⟨tree.inv.safe (forget_stock m),
      Inventory.mutation tree (forget_stock m) m.ready.good.2⟩
  }

omit [DecidableEq F] [Fintype V] in
theorem Forked.stocked (h : c.Forked P) : c.Forked (c.stocked P) :=
  fun {_ _ _ _} hp => h hp.1

/-- Forget the extra field without changing the returned endpoints,
bucket numbers, separation test, or minimal level sum. -/
theorem stocked_hit {x y : V} (h : c.model.Hit (c.stocked P) s k x y) :
    c.model.Hit P s k x y :=
  ⟨h.1.1,h.2⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary

variable {F : Type} [Field F] [DecidableEq F] {r n N : ℕ}
  {s : UMP.Selection n} {Z : Finset (Fin r)}
  {P : State (Vertex n r (N+1)) F → Prop} {A : Vertex n r (N+1) → Vertex n r (N+1) → F}

theorem off_input (i : ℕ) (b : Bool) :
    (setup s Z N).reserve i b ∉ (setup s Z N).roots ∧
      (setup s Z N).reserve i b ∉ (setup s Z N).input := by
  simp [setup]

/-- The same tree, guard and initialization hypotheses with no
separate stock or pending-pool assumptions on reachable states. -/
theorem stocked (tree : (setup s Z N).SearchTree P) (forked : (setup s Z N).Forked P)
    (init : P ((setup s Z N).start A)) :
    let c := setup s Z N
    c.SearchTree (c.stocked P) ∧ c.Forked (c.stocked P) ∧
      c.stocked P (c.start A) ∧
      (∀ t, c.stocked P t → c.Stock t) ∧
      (∀ t, c.stocked P t → Config.PendingPool t) :=
  ⟨tree.stocked,forked.stocked,⟨init,Config.Inventory.start _ _⟩,
    fun t h => h.2.stock (tree.inv.space t h.1) off_input,
    fun _ h => h.2.pool⟩

end UMP.HI.Reverse
