import UMP.HIPivotLabels

/-!
# The two path updates imply the round laws

This form uses one fixed row side and original-endpoint test. The
initial and subsequent tables are lists, no position guard or numerical
level equation is assumed of a post-state. The remaining obligations
are the construction of each arm and the structural invariant P.
-/

namespace UMP.HI.Model

variable {S V F : Type} [Field F] [DecidableEq V] [Fintype V]
  {m : Model S V} {s : S} {P : S → Prop} {base real : V → Bool}

/-- The transition certificates are local to an executed guard. -/
structure PathUpdates (m : Model S V) (F : Type) [Field F] (P : S → Prop)
    (base real : V → Bool) : Prop where
  width : Fintype.card V ≤ m.width
  grow : ∀ {s k i j u y}, m.Growing P k i j s → i < m.width → j < m.inputs →
    m.vl s k i = some u → m.input j = some y → m.unseen s y = true → m.edge s u y = true →
    let t := m.discover s k u y (m.edge s u (m.mate y))
    P t ∧ ∃ (A : V → V → F) (v : VL V) (paths : V → List V),
      m.Readout s t A base v ∧ m.Lower s t v base real paths k y ∧
      m.Numerical s t base A (m.line y) (fun _ z => m.line y z)
  shrink : ∀ {s k h i j x y}, m.Inspecting P k h i j s → k < h → h ≤ 2*k+1 →
    i < m.width → j < m.width → m.vl s h i = some x → m.vl s (2*k+1-h) j = some y →
    m.edge s x y = true → m.separate s x y = true → m.sameRoot s x y = true →
    let t := m.merge s k x y
    P t ∧ ∃ (A : V → V → F) (v : VL V) (paths : V → List V)
      (o : Tree V) (new : V → Prop) (xs : List V),
      m.Readout s t A base v ∧ m.Arms s t A v base real paths o new xs k h x y ∧
      m.Numerical s t base A new o.via

theorem PathUpdates.updates (pu : m.PathUpdates F P base real) : m.Updates F P where
  grow := by
    intro s k i j u y g hi hj slot input unseen edge
    obtain ⟨good,A,v,paths,r,lo,op⟩ := pu.grow g hi hj slot input unseen edge
    have a := lo.append r unseen
    have bins := Bins.of_table lo.after (lo.good r slot unseen edge) pu.width r.input
    refine ⟨good,A,base,m.line y,a.slots r.old r.unseen r.apart,bins,op,lo.seen,?_,?_⟩
    · rintro z (rfl | rfl)
      · exact ⟨unseen,j,input⟩
      · exact ⟨lo.unseen,lo.found⟩
    · intro p b z pos nz
      obtain ⟨_,hz,eq⟩ := a.at_end pos nz
      have ez := List.mem_singleton.mp hz
      subst z
      exact eq.symm.trans lo.level
  shrink := by
    intro s k h i j x y g kh hh hi hj high low edge sep same
    obtain ⟨good,A,v,paths,o,new,xs,r,arms,op⟩ :=
      pu.shrink g kh hh hi hj high low edge sep same
    have bins := Bins.of_table arms.after (arms.good r hh) pu.width r.input
    exact ⟨good,A,base,new,o,(arms.append r).slots r.old r.unseen r.apart,
      bins,op,arms.ord,arms.suffix r hh high low edge⟩

/-- The scanner starts with just the roots. The hit predicate includes
minimality of the current level sum. -/
theorem PathUpdates.freeze (pu : m.PathUpdates F P base real)
    {roots : List V} {A : V → V → F} (ok : P s)
    (read : m.vl s = (VL.init roots).read)
    (nd : roots.Nodup) (rows : ∀ x ∈ roots, base x = true)
    (input : ∀ j y, m.input j = some y → j < m.inputs)
    (bi : Bipartite base A) (rep : ∀ x y, m.edge s x y = true ↔ Adj A x y)
    (k : ℕ) : Ensures (m.Grown P k) (m.Hit P) (m.freeze k s) :=
  pu.updates.law.freeze_spec ok
    ((Bins.of_table read (.init nd rows) pu.width input).fits bi rep) k

end UMP.HI.Model
