import UMP.HIMergeRank

/-! # Dynamic exhaustion of an inner or outer HI loop

An exhausted bound may skip many machine slots. The successor cursor
then has the same properties it would have had after visiting them one
at a time. -/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Model

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {k i j h : ℕ} {c : Config V} {P : State V F → Prop} {s : State V F}

theorem skipLowerInner (iv : c.Invariant P) (prefixPlan : Span.Prefix (c.screen (F := F)))
    (g : c.model.Growing P k i j s) (skip : prefixPlan.size k ≤ j) :
    c.model.Growing P k i (c.model (F := F)).inputs s := by
  refine ⟨g.good,g.fits,g.edge,?_⟩
  intro p a b free
  have before := g.free p a b free
  have core := iv.core _ g.good
  have live : c.screen.Free s p a b := by
    simp only [Free,core.screen_edge,core.screen_vl]
    exact free
  have lim := prefixPlan.valid s p a b live (g.fits.free _ _ _ free).2
  by_cases eq : k = p
  · subst p; omega
  · omega

theorem skipLowerOuter (g : c.model.Growing P k i 0 s) (skip : s.vl.size k ≤ i) :
    c.model.Growing P k (c.model (F := F)).width 0 s := by
  refine ⟨g.good,g.fits,g.edge,?_⟩
  intro p a b free
  have before := g.free p a b free
  obtain ⟨x,y,u,_⟩ := free
  have bound : a < s.vl.size p := by
    by_contra! le
    change s.vl.read p a = _ at u
    rw [VL.vacant le] at u
    contradiction
  by_cases eq : k = p
  · subst p; omega
  · omega

theorem skipUpperInner (g : c.model.Inspecting P k h i j s)
    (skip : s.vl.size (2*k+1-h) ≤ j) :
    c.model.Inspecting P k h i (c.model (F := F)).width s := by
  refine ⟨g.toGrown,?_⟩
  intro p a q b edge sum
  have before := g.cursor p a q b edge sum
  obtain ⟨_,x,y,_,v,_⟩ := edge
  have bound : b < s.vl.size q := by
    by_contra! le
    change s.vl.read q b = _ at v
    rw [VL.vacant le] at v
    contradiction
  by_cases eq : h = p
  · rw [show 2*k+1-h = q by omega] at skip
    omega
  · omega

theorem skipUpperOuter (g : c.model.Inspecting P k h i 0 s) (skip : s.vl.size h ≤ i) :
    c.model.Inspecting P k h (c.model (F := F)).width 0 s := by
  refine ⟨g.toGrown,?_⟩
  intro p a q b edge sum
  have before := g.cursor p a q b edge sum
  obtain ⟨_,x,y,u,_⟩ := edge
  have bound : a < s.vl.size p := by
    by_contra! le
    change s.vl.read p a = _ at u
    rw [VL.vacant le] at u
    contradiction
  by_cases eq : h = p
  · subst p; omega
  · omega

end UMP.UnitCost.HIFork
