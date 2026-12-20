import UMP.UnitHICells
import UMP.UnitHISkip

/-! # Metering the actual guarded scheduler with executable exits -/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Reverse HI.Reverse.Heads
open HI.Model HI.Meter HI.Meter.Augmented

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {n r m k i j h : ℕ} {c : Config V} {M : V → V → F} {P : State V F → Prop}
    (A : PairMatrix F r n) (e : V ≃ Fin m)

def window (c : Config V) : Span (hooks (F := F) c).attach :=
  (hooks c).window ((Recorder.actions c).window c.span)

def plan (p : Span.Prefix (c.screen (F := F))) : Span.Prefix (hooks (F := F) c).attach :=
  (hooks c).plan ((Recorder.actions c).plan p)

theorem scanLower (iv : c.Invariant P) (p : Span.Prefix (c.screen (F := F))) (k : ℕ) :
    Tracks Budget (atState (c.model.Ready P k)) (atState (c.model.Grown P k))
      (((compute A e c).window (window c)).countLower ((compute A e c).plan (plan p)) k)
      ((window c).countLower (plan p) k) := by
  have row (i : ℕ) (hi : i < (c.model (F := F)).width) :=
    (Tracks.brief (fun j => atState (c.model.Growing P k i j))
      (fun _ => p.size k) (c.model (F := F)).inputs
      (fun _ hj => lowCell A e iv hi hj)
      (fun _ _ _ g skip => skipLowerInner iv p g skip)).map
      (K := atState (c.model.Growing P k (i+1) 0)) (fun _ g => Model.Growing.endRow g)
  have outer := (Tracks.brief (fun i => atState (c.model.Growing P k i 0))
    (fun z => z.1.1.vl.size k) (c.model (F := F)).width row
    (fun _ _ _ g skip => skipLowerOuter g skip)).map
    (K := atState (c.model.Grown P k)) (fun _ g => Model.Growing.finish g)
  intro z b ready
  exact outer z b (Model.Ready.start ready)

theorem scanBucket (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M)))
    (hk : k < h) (hh : h ≤ 2*k+1) :
    Tracks Budget
      (atState (c.model.Inspecting (c.Context (c.History M)) k h 0 0))
      (atState (c.model.Inspecting (c.Context (c.History M)) k (h+1) 0 0))
      (((compute A e c).window (window c)).countBucket k h)
      ((window c).countBucket k h) := by
  let P := c.Context (c.History M)
  have row (i : ℕ) (hi : i < (c.model (F := F)).width) :=
    (Tracks.brief (fun j => atState (c.model.Inspecting P k h i j))
      (fun z => z.1.1.vl.size (2*k+1-h)) (c.model (F := F)).width
      (fun _ hj => highCell A e bank iv hk hh hi hj)
      (fun _ _ _ g skip => skipUpperInner g skip)).map
      (K := atState (c.model.Inspecting P k h (i+1) 0)) (fun _ g => Model.Inspecting.endRow g)
  exact (Tracks.brief (fun i => atState (c.model.Inspecting P k h i 0))
    (fun z => z.1.1.vl.size h) (c.model (F := F)).width row
    (fun _ _ _ g skip => skipUpperOuter g skip)).map
    (K := atState (c.model.Inspecting P k (h+1) 0 0)) (fun _ g => Model.Inspecting.endBucket g)

theorem scanUpper (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M))) (k : ℕ) :
    Tracks Budget
      (atState (c.model.Grown (c.Context (c.History M)) k))
      (atState (c.model.Ready (c.Context (c.History M)) (k+1)))
      (((compute A e c).window (window c)).countUpper k)
      ((window c).countUpper k) := by
  let P := c.Context (c.History M)
  have upper := (Tracks.all (fun i => atState (c.model.Inspecting P k (k+1+i) 0 0))
    (k+1) (fun i hi => scanBucket A e bank iv (h := k+1+i) (k := k) (by omega) (by omega))).map
    (K := atState (c.model.Ready P (k+1))) (fun _ g => Model.Inspecting.finish g)
  intro z b done
  exact upper z b (Model.Grown.start done)

def counted {w : ℕ} (sort : c.Sorted w) (M : V → V → F) (k : ℕ) :=
  let d := compute A e c
  (d.window (window c)).countRounds (d.plan (plan (Config.layout sort).prefixPlan))
    k (((c.start M,[]),[]),0)

theorem counted_spec (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M)))
    (init : c.Context (c.History M) (c.start M)) {w : ℕ} (sort : c.Sorted w) (k : ℕ) :
    Good Budget (counted A e sort M k) (Heads.measured sort M k) := by
  let P := c.Context (c.History M)
  have a := iv.core _ init
  have tab := a.readout (t := c.start M) (fun _ l => l) (fun _ _ e => e)
  have fit := (Model.Bins.of_table tab.read a.good iv.paths.width tab.input).fits a.bi tab.old
  have rounds := Tracks.all (fun i => atState (c.model.Ready P i)) k (fun i _ =>
    (scanLower A e iv (Config.layout sort).prefixPlan i).seq (scanUpper A e bank iv i))
  exact (rounds (((c.start M,[]),[]),0) (Nat.zero_le _) (initial init fit)).1

end UMP.UnitCost.HIFork
