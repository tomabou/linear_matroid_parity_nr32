import UMP.UnitSpaceEnd

/-! # Uniform workspace for the full sweep of blocking phases -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Dictionary Augment Cover Layers HI.Config
variable {q d m a k : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F} {T : Stored.Packed F s Z}
open Root.UnitStep.Stack HI.Face.Stair.Logged HI.Face.Stair.Logged.Compact
open HI.PhaseLink.Reduced.Static.Stream.Prune
variable {C δ : ℝ}

theorem repeated_short {buf : ℕ → Buffers F} (space : ∀ i, Room n r m (buf i))
    (rate : Rate R hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (i f : ℕ) (rd : Ready A (i+2) s)
    (hi : i+2+f ≤ longLayer r) :
    let x := encode s Z T
    let z := iterate (fun j => firstAt A R hq (buf j) j) (List.range' i f) x
    let y := Phased.sweep R hq r n i f x
    BoundedBy z y ∧ ∃ t, y.1 = UnitIteration.stored t ∧ ValidInput A t := by
  have hn : 0 < n := by have := dim ad; have := ad.1; omega
  induction f generalizing i s Z with
  | zero => exact ⟨⟨rfl,le_rfl⟩,⟨s,Z,T⟩,rfl,h,good⟩
  | succ f ih =>
    have upper : i+2 < longLayer r := by omega
    obtain ⟨out,le⟩ := (space i).first A R hq ad h good cap i rd upper
    have next := (Phased.firstAt_spec R hq hn T i).1
    obtain ⟨⟨g,update⟩,read⟩ := turn_valid A R hq rate pos hd ad h good cap rd (by omega) upper
    obtain ⟨⟨res,cost⟩,tail⟩ := ih g update (i+1) read (by omega)
    dsimp only
    rw [List.range'_succ,iterate,Phased.sweep_next]
    dsimp only
    rw [out,next]
    exact ⟨⟨res,Nat.add_le_add (Nat.add_le_add_right le _) cost⟩,tail⟩

end UMP.UnitCost.ProbeCell
