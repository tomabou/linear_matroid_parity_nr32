import UMP.UnitSpaceRound
import UMP.UnitCellChain
import UMP.UnitStepBody

/-! # Scalar costs on restored input, without reserving room for later calls -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Dictionary Augment Cover Layers HI.Config
variable {q d m a k : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F} {T : Stored.Packed F s Z}

theorem packed_run (hn : 0 < n) (tail : Bool) (i : ℕ)
    (localFee :
      let z := perform A R hq b T tail i
      let y := UnitIteration.phase R hq T tail i
      z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2 ≤ y.2.2) :
    let x := ((tail,i),encode s Z T)
    let z := packedRun A R hq b x
    let y := UnitIteration.run R hq r n x
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  dsimp only [packedRun,UnitIteration.run]
  rw [(UnitSecond.decode_spec T hn).1]
  obtain ⟨out,flag,cost⟩ := localFee
  dsimp only
  rw [out,flag]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left cost _) _) 12⟩

theorem Room.first (w : Room n r m b) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (cap : FitsSize n r m)
    (i : ℕ) (rd : Ready A (i+2) s) (hi : i+2 < longLayer r) :
    let z := firstAt A R hq b i (encode s Z T)
    let y := Phased.firstAt R hq r n i (encode s Z T)
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  have hn : 0 < n := by have := dim ad; have := ad.1; omega
  obtain ⟨res,le⟩ := w.blocking A R hq ad h good cap rd (by omega) hi
  obtain ⟨out,cost⟩ := packed_run (T:=T) (b:=b) A R hq hn false (i+2) ⟨res,rfl,le⟩
  dsimp only [firstAt,Phased.firstAt]
  rw [out]
  exact ⟨rfl,by omega⟩

theorem Room.last (w : Room n r m b) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (cap : FitsSize n r m) (i : ℕ) :
    let z := lastAt A R hq b i (encode s Z T)
    let y := Phased.lastAt R hq r n i (encode s Z T)
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  have hn : 0 < n := by have := dim ad; have := ad.1; omega
  obtain ⟨out,cost⟩ := packed_run (T:=T) (b:=b) A R hq hn true 0
    (w.terminal A R hq ad h good cap)
  dsimp only [lastAt,Phased.lastAt]
  exact ⟨out,by omega⟩

end UMP.UnitCost.ProbeCell
