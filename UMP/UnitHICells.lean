import UMP.UnitHIMerge

/-! # The two cells of a counted, screened HI scan -/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Reverse HI.Reverse.Heads
open HI.Model HI.Meter HI.Meter.Augmented

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {n r m k i j h : ℕ} {c : Config V} {M : V → V → F} {P : State V F → Prop}
    (A : PairMatrix F r n) (e : V ≃ Fin m)

def atState (I : State V F → Prop) (z : Journal V F) := I z.1.1

omit [Field F] [DecidableEq F] [DecidableEq V] [Fintype V] in
private theorem post {I : State V F → Prop} {H : State V F → ℕ → V → V → Prop}
    {z : HI.Result (Journal V F) V}
    (p : Ensures I H (forget (forget z))) :
    Ensures (atState I) (fun _ _ _ _ => True) z := by
  cases z with
  | done => exact p
  | hit => exact trivial

omit [DecidableEq V] [Fintype V] in
private theorem anyLog {S W : Type} {m : Model S V} (d : EventLog m W) :
    d.Stable (fun _ => True) := ⟨fun _ _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩

private theorem liftLower (iv : c.Invariant P) (z : Journal V F)
    (stage : c.model.Growing P k i j z.1.1)
    (hi : i < (c.model (F := F)).width) (hj : j < (c.model (F := F)).inputs) :
    Ensures (atState (c.model.Growing P k i (j+1))) (fun _ _ _ _ => True)
      ((hooks c).attach.growOne k i j z) := by
  have core := iv.core _ stage.good
  have spec := iv.paths.updates.law.growOne_spec stage hi hj
  have eq₁ := congrArg Prod.fst (((anyLog (hooks c)).lowerCell k i j) z trivial).1
  have eq₂ := congrArg Prod.fst (((anyLog (Recorder.actions c)).lowerCell k i j) z.1 trivial).1
  simp only [erasure,single] at eq₁ eq₂
  apply post (H := c.model.Hit P)
  rw [eq₁,eq₂]
  simp only [growOne,core.screen_vl,core.screen_edge]
  exact spec

theorem lowCell (iv : c.Invariant P) (hi : i < (c.model (F := F)).width)
    (hj : j < (c.model (F := F)).inputs) :
    Tracks Budget (atState (c.model.Growing P k i j)) (atState (c.model.Growing P k i (j+1)))
      (single ((compute A e c).attach.growOne k i j))
      (single ((hooks c).attach.growOne k i j)) := by
  intro z b stage
  refine ⟨?_,liftLower iv z.1 stage hi hj⟩
  unfold single growOne
  dsimp only [Stripe.Replacement.attach]
  cases (hooks c).attach.vl z.1 k i with
  | none => exact ⟨rfl,b⟩
  | some x =>
    cases (hooks (F := F) c).attach.input j with
    | none => exact ⟨rfl,b⟩
    | some y =>
      change Good Budget (if (hooks c).attach.unseen z.1 y && (hooks c).attach.edge z.1 x y then
        .done ((compute A e c).grow z k x y ((hooks c).attach.edge z.1 x ((hooks c).attach.mate y)))
        else .done z,1) _
      by_cases u : ((hooks c).attach.unseen z.1 y && (hooks c).attach.edge z.1 x y) = true
      · simp only [ite_eq_left u]
        exact ⟨rfl,grow_budget A e c z k x y _ b⟩
      · simp only [ite_eq_right u]
        exact ⟨rfl,b⟩

private theorem liftUpper (iv : c.Invariant P) (z : Journal V F)
    (stage : c.model.Inspecting P k h i j z.1.1)
    (hk : k < h) (hh : h ≤ 2*k+1)
    (hi : i < (c.model (F := F)).width) (hj : j < (c.model (F := F)).width) :
    Ensures (atState (c.model.Inspecting P k h i (j+1))) (fun _ _ _ _ => True)
      ((hooks c).attach.inspectOne k h i j z) := by
  have core := iv.core _ stage.good
  have spec := iv.paths.updates.law.inspectOne_spec stage hk hh hi hj
  have eq₁ := congrArg Prod.fst (((anyLog (hooks c)).upperCell k h i j) z trivial).1
  have eq₂ := congrArg Prod.fst (((anyLog (Recorder.actions c)).upperCell k h i j) z.1 trivial).1
  simp only [erasure,single] at eq₁ eq₂
  apply post (H := c.model.Hit P)
  rw [eq₁,eq₂]
  simp only [inspectOne,core.screen_vl,core.screen_edge]
  exact spec

theorem highCell (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M)))
    (hk : k < h) (hh : h ≤ 2*k+1) (hi : i < (c.model (F := F)).width)
    (hj : j < (c.model (F := F)).width) :
    Tracks Budget (atState (c.model.Inspecting (c.Context (c.History M)) k h i j))
      (atState (c.model.Inspecting (c.Context (c.History M)) k h i (j+1)))
      (single ((compute A e c).attach.inspectOne k h i j))
      (single ((hooks c).attach.inspectOne k h i j)) := by
  intro z b stage
  refine ⟨?_,liftUpper iv z.1 stage hk hh hi hj⟩
  have core := iv.core _ stage.good
  unfold single inspectOne
  dsimp only [Stripe.Replacement.attach]
  cases hx : (hooks c).attach.vl z.1 h i with
  | none => exact ⟨rfl,b⟩
  | some x =>
    cases hy : (hooks c).attach.vl z.1 (2*k+1-h) j with
    | none => exact ⟨rfl,b⟩
    | some y =>
      change Good Budget (if (hooks c).attach.edge z.1 x y && (hooks c).attach.separate z.1 x y then
        if (hooks c).attach.sameRoot z.1 x y then .done ((compute A e c).join z k x y)
        else .hit z k x y else .done z,1) _
      by_cases u : ((hooks c).attach.edge z.1 x y && (hooks c).attach.separate z.1 x y) = true
      · simp only [ite_eq_left u]
        by_cases v : (hooks c).attach.sameRoot z.1 x y = true
        · simp only [ite_eq_left v]
          obtain ⟨edge,sep⟩ := Bool.and_eq_true_iff.mp u
          change c.screen.vl z.1.1.1 h i = _ at hx
          change c.screen.vl z.1.1.1 (2*k+1-h) j = _ at hy
          change c.screen.edge z.1.1.1 x y = _ at edge
          rw [core.screen_vl] at hx hy
          rw [core.screen_edge] at edge
          have ctx := stage.good
          have guard : c.MergeScan z.1.1.1 k x y := ⟨h,i,j,
            ⟨⟨⟨⟨ctx.1.1,ctx.1.2.1,ctx.1.2.2.1⟩,ctx.2⟩,stage.fits,stage.edge,stage.free⟩,stage.cursor⟩,
            hk,hh,hi,hj,hx,hy,edge,sep,v⟩
          obtain ⟨same,fee⟩ := join_budget A e z bank b guard
          refine ⟨?_,fee⟩
          simp only [erasure,forget,same]
        · simp only [ite_eq_right v]
          exact ⟨rfl,b⟩
      · simp only [ite_eq_right u]
        exact ⟨rfl,b⟩

end UMP.UnitCost.HIFork
