import UMP.HISpare
import UMP.HIReadStop

/-!
# Recover the full invariant without a reserve hypothesis

The geometric obligations may use the freshness of the next pair at
the current state. They have no obligation about unused slots after
a mutation. Every mutation strictly decreases the number of blocks
of original input endpoints, even when reusing an old bud.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k : ℕ} {P : State V F → Prop}

structure GeometryLaw (c : Config V) (P : State V F → Prop) : Prop where
  core : ∀ s, P s → c.Space s → c.Core s
  shape : ∀ {s k h i j u v}, c.Space s → c.model.Inspecting P k h i j s →
    k < h → h ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
    c.model.vl s h i = some u → c.model.vl s (2*k+1-h) j = some v →
    c.model.edge s u v = true → c.model.separate s u v = true →
    c.model.sameRoot s u v = true → c.Geometry s u v
  safe : ∀ {s k t}, c.Space s → c.model.Mutation P s k t → P t

theorem Invariant.geometryLaw (a : c.Invariant P) : c.GeometryLaw P :=
  ⟨fun s h _ => a.core s h,fun _ => a.shape,fun _ => a.safe⟩

theorem GeometryLaw.step (law : c.GeometryLaw P) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (m : c.model.Mutation P s k t) (a : c.Supply s) :
    P t ∧ c.Supply t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  have sp := a.space bank
  have core := law.core _ m.ready.good sp
  refine ⟨law.safe sp m,?_⟩
  cases m with
  | grow _ _ _ slot inp un edge =>
    exact a.grow bank core slot inp un edge (ne _ (List.mem_of_getElem? inp)) _
  | blossom scan kh hh hi hj high low edge sep same =>
    have shape := law.shape sp scan kh hh hi hj high low edge sep same
    exact a.blossom bank core shape high edge sep _

theorem GeometryLaw.recover (law : c.GeometryLaw P) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) :
    c.Invariant (fun s => P s ∧ c.Supply s) where
  core s h := law.core s h.1 (h.2.space bank)
  space _ h := h.2.space bank
  shape := fun {_ _ _ _ _ _ _} g => law.shape (g.good.2.space bank)
    ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩
  safe := by
    intro s k t m
    have step : c.model.Mutation P s k t := by
      cases m with
      | grow g i j u v b e => exact .grow ⟨g.good.1,g.fits,g.edge,g.free⟩ i j u v b e
      | blossom g kh hh i j u v b e h =>
        exact .blossom ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩ kh hh i j u v b e h
    obtain ⟨ok,sup,_⟩ := law.step bank ne step m.ready.good.2
    exact ⟨ok,sup⟩

/-- Count all guarded changes including insertions and reuses. -/
inductive Changes (c : Config V) (P : State V F → Prop) (s : State V F) :
    ℕ → State V F → Prop where
  | refl : Changes c P s 0 s
  | next {m u k t} : Changes c P s m u → c.model.Mutation P u k t → Changes c P s (m+1) t

theorem GeometryLaw.changes (law : c.GeometryLaw P) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.Supply s)
    {m : ℕ} (tr : c.Changes P s m t) :
    c.Supply t ∧ m + (c.inputBlocks t).card ≤ (c.inputBlocks s).card := by
  induction tr with
  | refl => exact ⟨init,by omega⟩
  | next _ step ih =>
    obtain ⟨_,sup,drop⟩ := law.step bank ne step ih.1
    exact ⟨sup,by have := ih.2; omega⟩

theorem Invariant.finish (inv : c.Invariant P) {A : V → V → F}
    (init : P (c.start A)) (k : ℕ) : P (c.before A k).state := by
  have a := inv.core _ init
  have tab := a.readout (t := c.start A) (fun _ l => l) (fun _ _ e => e)
  have res := inv.paths.updates.law.rounds_spec init
    ((Model.Bins.of_table tab.read a.good inv.paths.width tab.input).fits a.bi tab.old) k
  unfold before
  cases e : c.model.rounds k (c.start A) with
  | done t => rw [e] at res; exact res.good
  | hit t j x y => rw [e] at res; exact res.1

end UMP.HI.Config
