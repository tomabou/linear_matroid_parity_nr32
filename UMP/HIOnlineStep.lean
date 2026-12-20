import UMP.HITwoHeads
import UMP.HITwoGrowAxis
import UMP.HICacheScan

/-! # Online sparse numerical updates inside the two guarded callbacks

The non-numerical update keeps the old table. The new numerical state
is assembled once from edits on the opposite lane. Read candidates
and emitted scalar assignments have separate counters.
-/
namespace UMP.HI.Reverse.Heads.Online
open Model Config Recorder

abbrev Input (V F : Type) := (State V F × List (Step2 V)) × List (Step2 V × V)
abbrev Work (V : Type) := (List V × List V) × ℕ × ℕ

variable {V F : Type} [DecidableEq V]

/-- The metadata of a pivot, with no recursive numerical table. -/
private def pivotData (s : State V F) (d : Step2 V) : State V F :=
  {s with
    path := s.liftPath d
    frag := fun x => if x = d.tip then [x] else s.frag x
    pos := s.shift d
    bound := s.bound + 1
    known := fun x => s.known x || x == d.bud || x == d.tip
    labeled := fun x => s.labeled x || x == d.tip
    retired := fun x => s.retired x || x == d.g
    upper := fun x => if x = d.bud ∨ x = d.tip then d.bud else s.upper x
    parent := s.redirect d
    dummy := insert (d.tip,d.bud) s.dummy
    used := s.used + 1
    pool := d.swap s.pool}

variable [Field F] [DecidableEq F]

def advance (z : Input V F × Work V) (after : State V F) (d : Step2 V) (b : V) :
    Input V F × Work V :=
  let a := z.2.1
  let lane := if d.tipRow then a.1 else a.2
  let edits := d.liveEdits z.1.1.1.A b lane
  let t := {after with A := Step2.commit z.1.1.1.A edits}
  let next := if d.tipRow then (a.1,d.bud::a.2) else (d.bud::a.1,a.2)
  (((t,d :: z.1.1.2),(d,b) :: z.1.2),next,z.2.2.1 + lane.length,z.2.2.2 + edits.length)

def Cases (z : Input V F × Work V) (next : Input V F) (out : Input V F × Work V) : Prop :=
  (out = (next,z.2) ∧ next.2 = z.1.2 ∧ next.1.2 = z.1.1.2 ∧ next.1.1.A = z.1.1.1.A) ∨
  ∃ d b t, next = ((t,d :: z.1.1.2),(d,b) :: z.1.2) ∧
    t.A = d.after z.1.1.1.A ∧ out = advance z t d b

variable [Fintype V]

def callbacks (c : Config V) : Stripe.Replacement (hooks (F := F) c).attach (Work V) where
  grow z k x y flag :=
    let s := z.1.1.1
    let p := c.prepare s x y
    if flag then
      let d := c.make s x y (c.pair y)
      let t := pivotData p d
      let out := c.lower t (s.path x ++ [d.bud,d.tip]) y (some d.tip)
      advance z (out.join k d.inside d.bud d.tip) d (c.mate y)
    else
      (((c.lower p (s.path x) y none,z.1.1.2),z.1.2),z.2)
  join z k x y :=
    let s := z.1.1.1
    match s.fork x y with
    | none => z
    | some f =>
      if f.left = f.right then
        match f.high.head? with
        | none => z
        | some g =>
          let d := c.make s f.left g (f.inside s)
          let t := pivotData s d
          let out := t.install c (t.batch c f) (t.armsPath f x y) (some (d.g,d.bud))
          advance z (out.join k d.inside d.bud d.tip) d (f.low.head?.getD g)
      else (((c.reuse s k x y f,z.1.1.2),z.1.2),z.2)

theorem grow_cases (c : Config V) (z : Input V F × Work V) (k : ℕ) (x y : V) (flag : Bool) :
    Cases z ((hooks c).attach.discover z.1 k x y flag) ((callbacks c).grow z k x y flag) := by
  cases flag
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · let s := z.1.1.1
    let d := c.make s x y (c.pair y)
    exact .inr ⟨d,c.mate y,c.instant s k x y d,rfl,rfl,rfl⟩

theorem join_cases (c : Config V) (z : Input V F × Work V) (k : ℕ) (x y : V) :
    Cases z ((hooks c).attach.merge z.1 k x y) ((callbacks c).join z k x y) := by
  simp only [callbacks,EventLog.attach,hooks,Recorder.actions,screen,model,interface,Config.merge]
  cases z.1.1.1.fork x y with
  | none => exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | some f =>
    by_cases eq : f.left = f.right
    · simp only [ite_eq_left eq]
      cases f.high.head? with
      | none => exact .inl ⟨rfl,rfl,rfl,rfl⟩
      | some g =>
        let s := z.1.1.1
        let d := c.make s f.left g (f.inside s)
        exact .inr ⟨d,f.low.head?.getD g,c.insertArm s k x y f d,rfl,rfl,rfl⟩
    · simp only [ite_eq_right eq]
      exact .inl ⟨rfl,rfl,rfl,rfl⟩

end UMP.HI.Reverse.Heads.Online
