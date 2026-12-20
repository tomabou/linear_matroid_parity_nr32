import UMP.UnitSpaceShort
import UMP.UnitCellCore

/-! # Both loops with arbitrary old contents at each iteration -/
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

def cycling (buf : Bool → ℕ → Buffers F) (x : Phased.Start F) :=
  let u := iterate (fun j => firstAt A R hq (buf false j) j) (List.range' 0 x.1) x.2
  let v := stopping (fun j => lastAt A R hq (buf true j) j) (List.range' 0 (r/2+1)) u.1
  (v.1.1,(1+1+1+u.2)+(11+1+1+v.2+1+1)+1)

theorem cycling_le {buf : Bool → ℕ → Buffers F} (space : ∀ t i, Room n r m (buf t i))
    (rate : Rate R hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A 2 s) :
    let x := (longLayer r - 2, encode s Z T)
    BoundedBy (cycling A R hq buf x) (Phased.exe R hq r n x) := by
  obtain ⟨⟨out,cost⟩,y,e,g,update⟩ := repeated_short A R hq (space false) rate pos hd ad
    h good cap 0 (longLayer r - 2) rd (by unfold longLayer; omega)
  obtain ⟨last,pay⟩ := repeated_terminal A R hq (space true) ad g update cap 0 (r/2+1)
  dsimp only [cycling,Phased.exe]
  rw [out]
  unfold UnitIteration.stored at e
  rw [e]
  refine ⟨?_,?_⟩
  · dsimp only
    rw [last]
  unfold Phased.finish at pay ⊢
  omega

theorem Room.later (w : Room n r m b) (rate : Rate R hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A 2 s) (x : Front.State F) (enc : x.2.1 = encode s Z T) :
    BoundedBy (ProbeCell.later A R hq b x) ((Complete.more R hq).run A x) := by
  obtain ⟨out,cost⟩ := cycling_le (buf:=fun _ _ => b) A R hq (fun _ _ => w)
    rate pos hd ad h good cap rd
  rw [Complete.more_eq]
  dsimp only [ProbeCell.later]
  rw [(Boundary.rounds_spec A ad.1).1,enc]
  exact ⟨out,Nat.add_le_add_right (Nat.add_le_add_left cost _) _⟩

end UMP.UnitCost.ProbeCell
