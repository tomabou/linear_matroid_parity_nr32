import UMP.HILocalPaths
import UMP.HIPhase

/-!
# Derive Local from Core along the real scan

The extra fields of Local need no hypotheses on the initial chart,
the updated table, or the order in which mutations arrive.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V]
    {s t : State V F} {c : Config V} {f : Fork V} {k : ℕ} {g x y : V}

theorem Maintained.discover (h : Maintained s) (hx : s.labeled x = true) (flag : Bool) :
    Maintained (c.discover s k x y flag) := by
  let w := c.prepare s x y
  have hw : Maintained w := h.prepare
  have hy : w.known y = true := by simp [w,Config.prepare,pair]
  have hm : w.known (c.mate y) = true := by simp [w,Config.prepare,pair]
  cases flag
  · exact hw.lower (hw.paths x) hy hm none
  · let d := c.make s x y (c.pair y)
    let v := w.pivot d
    have hv : Maintained v := hw.pivot hx
    have vis : Visible v (s.path x ++ [d.bud,d.tip]) :=
      ((hw.paths x).keep (by intro z hz; simp [v,State.pivot,hz])
        (by intro z hz; simp [v,State.pivot,hz])).add
          (visible_pair (by simp [v,State.pivot]) (by simp [v,State.pivot]))
    have lo := hv.lower (c := c) vis (y := y) (by simp [v,State.pivot,hy])
      (by simp [v,State.pivot,hm]) (some d.tip)
    apply lo.join
    intro z hz
    change (w.known z || z == d.bud || z == d.tip) = true
    simp only [w,Config.prepare,d,make,Bool.or_eq_true] at hz ⊢
    tauto

theorem Maintained.reuse (h : Maintained s) (r : c.Route s x y f) :
    Maintained (c.reuse s k x y f) := by
  unfold Config.reuse
  exact h.install.join r.known

variable [DecidableEq F]
theorem Maintained.insertArm (h : Maintained s) (r : c.Route s x y f)
    (m : c.NewArm s f g) : Maintained (c.insertArm s k x y f (c.step s f g)) := by
  have hv := h.pivot m.splice.anchor
  unfold Config.insertArm
  apply hv.install.join
  intro z hz
  change (s.known z || z == (c.step s f g).bud || z == (c.step s f g).tip) = true
  simp only [step,make,Bool.or_eq_true] at hz ⊢
  have := r.known z
  tauto

variable {P : State V F → Prop}

theorem BeforeStep.maintain (a : c.BeforeStep P) (m : c.model.Mutation P s k t)
    (old : Maintained s) : Maintained t := by
  have core := a.core _ m.ready.good
  cases m with
  | grow _ _ _ slot _ _ _ =>
    exact old.discover (core.ord.slots _ _ _ slot).1 _
  | @blossom h i j u v scan kh hh hi hj high low hit sep same =>
    obtain ⟨f,found,r,choice⟩ := (a.shape scan kh hh hi hj high low hit sep same).found
    change Maintained (c.merge s k u v)
    by_cases eq : f.left = f.right
    · obtain ⟨g,new⟩ := choice eq
      rw [new.merge found]
      exact old.insertArm r new
    · rw [reuse_eq eq found]
      exact old.reuse r

theorem Invariant.maintain (a : c.Invariant P) (m : c.model.Mutation P s k t)
    (old : Maintained s) : Maintained t :=
  a.beforeStep.maintain m old

theorem Invariant.withMaintained (a : c.Invariant P) :
    c.Invariant (fun s => P s ∧ Maintained s) where
  core s h := a.core s h.1
  space s h := a.space s h.1
  shape := fun {_ _ _ _ _ _ _} g => a.shape ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩
  safe := by
    intro s k t m
    have step : c.model.Mutation P s k t := by
      cases m with
      | grow g i j u v b e => exact .grow ⟨g.good.1,g.fits,g.edge,g.free⟩ i j u v b e
      | blossom g kh hh i j u v b e h =>
        exact .blossom ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩ kh hh i j u v b e h
    exact ⟨a.safe step,a.maintain step m.ready.good.2⟩

theorem BeforeStep.table (a : c.BeforeStep P) (s : State V F) (h : P s ∧ Maintained s) :
    c.Local s := ⟨a.core _ h.1,h.2.fixed,h.2.budget,fun z _ => h.2.paths z⟩

theorem Invariant.table (a : c.Invariant P) (s : State V F) (h : P s ∧ Maintained s) :
    c.Local s :=
  a.beforeStep.table s h

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r a : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

theorem fastStep_from_tree (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (inv : (setup s (Blocks.active A s) (2*n+r)).Invariant P)
    (simple : ∀ t, P t → SimplePaths t)
    (bud : ∀ ⦃t x y f⦄, P t → t.fork x y = some f →
      (setup s (Blocks.active A s) (2*n+r)).Route t x y f →
        f.left ≠ f.right → Inherit t f)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_of_invariant ha hs inv.withMaintained inv.table
    (fun t h => simple t h.1) (fun {_ _ _ _} h => bud h.1) ⟨ok,.start _ _⟩

end UMP.HI.Reverse
