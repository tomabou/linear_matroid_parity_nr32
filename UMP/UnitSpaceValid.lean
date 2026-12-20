import UMP.UnitSpaceRound

/-! # Dictionary invariants at the next phase boundary -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Dictionary Augment Cover Layers HI.Config HI.Meter.Augmented
variable {q d m a k : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F} {T : Stored.Packed F s Z}
open Root.UnitStep.Stack HI.Face.Stair.Logged HI.Face.Stair.Logged.Compact
open HI.PhaseLink.Reduced.Static.Stream.Prune
variable {C δ : ℝ}

def ValidInput (z : UnitSecond.Input F r n) :=
  ∃ h : Completed A z.chosen z.active, Stored.unpack z.table = fundamental h

theorem single_valid (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (cap : FitsSize n r m) :
    ValidInput A (UnitIteration.single R hq T).1 := by
  have big := Nat.le_add_right (2*n) r
  obtain ⟨g,_,_,_⟩ := signal ad h good cap (Nat.div_le_self r 2)
  dsimp only [UnitIteration.single]
  cases e : (scheduleLog T (2*n+r) (r/2)).1 with
  | done z =>
    obtain ⟨t,ds⟩ := z
    rw [e] at g
    obtain ⟨v,p⟩ := g.done_eq
    rw [p]
    exact ⟨h,good⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    rw [e] at g
    obtain ⟨v,p,contact⟩ := g.hit_eq
    have hit : (schedule T (2*n+r) (r/2)).1 = .hit t j x y := by
      rw [← (scheduleLog_spec T (2*n+r) (r/2)).1,erasure,e]; rfl
    obtain ⟨_,cert,update⟩ := Carry.schedule_hit h good big hit
    rw [p]
    dsimp only
    rw [contact.decode h good big hit,Carry.decode_eq]
    refine ⟨cert,?_⟩
    dsimp only
    rw [UnitRestore.exchange_eq,Stored.packedExchange_eq,Stored.tiledExchange_eq]
    exact update

theorem turn_valid (rate : Rate R hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := (UnitLater.turn R hq T a).1
    ValidInput A z ∧ Ready A (a+1) z.chosen := by
  have one := compressedPhase_spec (OnWalls.provides R hq (foldGraph_onWalls A) ad) h good rd lo hi
  obtain ⟨eq,_⟩ := scalarStep_spec R hq rate pos hd ad h good rd lo hi
  rw [← eq] at one
  obtain ⟨_,_,closed,g,update⟩ := one
  obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
  rw [(UnitLater.turn_spec R hq rate pos ad h good cap rd lo hi).1]
  exact ⟨⟨g,update⟩,seg.ready⟩

end UMP.UnitCost.ProbeCell
