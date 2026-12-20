import UMP.HIRecordModel
import UMP.HIReadBudget

/-! # Capturing the actual numerical operations of the screened search

The head is the most recent numerical update. Replay starts at the tail,
so copy masks and source indices always refer to the pre-insertion table.
Each event is a full Step2, including the two named copy sources.
-/

namespace UMP.HI.Reverse
open Meter Meter.Augmented Model

def replaySteps {V F : Type} [DecidableEq V] [Field F] (M : V → V → F)
    (ds : List (Step2 V)) := ds.foldr (fun d B => d.after B) M

namespace Recorder
variable {V F : Type} [DecidableEq V] [Field F]

def names (ds : List (Step2 V)) : Finset (V × V) :=
  (ds.map (fun d => (d.tip,d.bud))).toFinset

/-- The allocation index is determined by the suffix of earlier steps. -/
def Allocated (c : Config V) : List (Step2 V) → Prop
  | [] => True
  | d :: ds => d.bud = c.reserve ds.length (!d.tipRow) ∧
      d.tip = c.reserve ds.length d.tipRow ∧ d.tipRow = c.base d.c ∧ Allocated c ds

structure Spec (c : Config V) (M : V → V → F) (z : State V F × List (Step2 V)) : Prop where
  numeric : replaySteps M z.2 = z.1.A
  length : z.2.length = z.1.used
  pairs : names z.2 = z.1.dummy
  order : Allocated c z.2

variable {M : V → V → F} {c : Config V} {s : State V F} {ds : List (Step2 V)}

theorem start (c : Config V) (M : V → V → F) : Spec c M (c.start M,[]) := by
  exact ⟨rfl,rfl,by simp [Config.start,names],trivial⟩

theorem Spec.keep (h : Spec c M (s,ds)) {t : State V F}
    (a : t.A = s.A) (u : t.used = s.used) (d : t.dummy = s.dummy) : Spec c M (t,ds) :=
  ⟨h.numeric.trans a.symm,h.length.trans u.symm,h.pairs.trans d.symm,h.order⟩

theorem Spec.push (h : Spec c M (s,ds)) {t : State V F} (x y : V) (mask : V → Bool)
    (a : t.A = (c.make s x y mask).after s.A) (u : t.used = s.used + 1)
    (p : t.dummy = insert ((c.make s x y mask).tip,(c.make s x y mask).bud) s.dummy) :
    Spec c M (t,c.make s x y mask :: ds) := by
  have num : replaySteps M ds = s.A := h.numeric
  have len : ds.length = s.used := h.length
  have pairs : names ds = s.dummy := h.pairs
  constructor
  · exact (congrArg (c.make s x y mask).after num).trans a.symm
  · exact (congrArg Nat.succ len).trans u.symm
  · change names (_ :: ds) = t.dummy
    rw [p,← pairs]
    simp only [names,List.map_cons,List.toFinset_cons]
  · change Allocated c (_ :: ds)
    rw [Allocated,len]
    exact ⟨rfl,rfl,rfl,h.order⟩

variable [DecidableEq F] [Fintype V]

def actions (c : Config V) : EventLog (c.screen (F := F)) (List (Step2 V)) where
  grow s _ x y flag ds := if flag then c.make s x y (c.pair y) :: ds else ds
  join s _ x y ds :=
    match s.fork x y with
    | none => ds
    | some f =>
      if f.left = f.right then
        match f.high.head? with
        | none => ds
        | some g => c.make s f.left g (f.inside s) :: ds
      else ds

theorem stable (c : Config V) (M : V → V → F) :
    (actions c).Stable (Spec c M) := by
  constructor
  · rintro ⟨s,ds⟩ h k x y flag
    cases flag with
    | false => exact h.keep (t := c.discover s k x y false) rfl rfl rfl
    | true => exact h.push (t := c.discover s k x y true) x y (c.pair y) rfl rfl rfl
  · rintro ⟨s,ds⟩ h k x y
    change Spec c M (c.merge s k x y,(actions (F := F) c).join s k x y ds)
    simp only [Config.merge,actions]
    cases s.fork x y with
    | none => exact h
    | some f =>
      dsimp only
      by_cases e : f.left = f.right
      · simp only [ite_eq_left e]
        cases f.high.head? with
        | none => exact h
        | some g =>
          exact h.push (t := c.insertArm s k x y f (c.make s f.left g (f.inside s)))
            f.left g (f.inside s) rfl rfl rfl
      · simp only [ite_eq_right e]
        exact h.keep (t := c.reuse s k x y f) rfl rfl rfl

def measuredSteps {w : ℕ} (sort : c.Sorted w) (M : V → V → F) (k : ℕ) :=
  let d := actions (F := F) c
  (d.window c.span).countRounds (d.plan (Config.layout sort).prefixPlan) k (c.start M,[])

theorem measuredSteps_spec {w : ℕ} (sort : c.Sorted w) (M : V → V → F) (k : ℕ) :
    Good (Spec c M) (measuredSteps sort M k) (Config.measured sort M k) :=
  (stable c M).rounds c.span (Config.layout sort).prefixPlan k _ (start c M)

end Recorder
end UMP.HI.Reverse
