import UMP.HILevelsArms

/-! # Recover VL validity and bipartiteness from the actual mutation -/

namespace UMP.HI

theorem VL.eq_of_read {V : Type} {a b : VL V} (eq : a.read = b.read) : a = b := by
  cases a
  cases b
  congr
  funext p
  exact List.ext_getElem? fun i => congrFun (congrFun eq p) i

namespace Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}

theorem BeforeStep.queue (a : c.BeforeStep P) (step : c.model.Mutation P s k t) :
    t.vl.Good c.base ∧ Bipartite c.base t.A := by
  have core := a.core _ step.ready.good
  have sp := a.space _ step.ready.good
  cases step with
  | @grow i j u y scan hi hj slot inp un edge =>
    let flag := c.model.edge s u (c.mate y)
    have p := (core.virgin inp un).1
    obtain ⟨paths,h⟩ := core.lower_data sp flag slot inp un
    have read := core.grow_read (k := k) (u := u) sp p flag
    have eq : (c.discover s k u y flag).vl = s.vl.assign [c.mate y] c.real paths :=
      VL.eq_of_read h.after
    constructor
    · change (c.discover s k u y flag).vl.Good _
      rw [eq]
      exact h.good read slot un edge
    · change Bipartite c.base (c.discover s k u y flag).A
      cases flag
      · exact core.bi
      · exact (core.instant_valid sp p slot edge).preserved
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    have shape := a.shape scan kh hh hi hj high low edge sep same
    obtain ⟨w,f,r⟩ := shape.raised core sp high low edge
    constructor
    · have eq : (c.merge s k x y).vl =
          s.vl.assign (w.live (w.batch c f)) c.real (w.armsPath f x y) :=
        VL.eq_of_read r.arms.after
      change (c.merge s k x y).vl.Good _
      rw [eq]
      exact r.arms.good r.read hh
    · obtain ⟨b,found,_,branch⟩ := shape.found
      change Bipartite c.base (c.merge s k x y).A
      by_cases e : b.left = b.right
      · obtain ⟨g,m⟩ := branch e
        rw [m.merge found]
        exact (m.valid core sp).preserved
      · rw [reuse_eq e found]
        exact core.bi

end Config
end UMP.HI
