import UMP.UnitSpaceChain
import UMP.UnitCellProgram

/-! # Carrying the capacity bound through column reduction and early exit -/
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

theorem Room.core {ε : ℝ} (w : Room n r m b) (rate : Rate R hq C (ε/2))
    (pos : 0 < C) (he : 0 < ε) (ad : Admissible A) (cap : FitsSize n r m) :
    BoundedBy (ProbeCell.core A R hq b) ((Complete.core R hq).run A ()) := by
  obtain ⟨_,_,beg⟩ := Prefix.uniform rate pos he
  obtain ⟨mat,_,three,_⟩ := beg r n A ad
  obtain ⟨_,seg,_,_⟩ := three.1
  obtain ⟨g,good⟩ := three.2.1
  obtain ⟨out,cost⟩ := w.later A R hq rate pos (half_pos he).le ad g good cap seg.ready _ mat.1
  rw [Complete.core,Prefix.resume,Code.run,Code.run]
  dsimp only [ProbeCell.core]
  cases flag : (Prefix.stop.run A ((Prefix.prepare R hq).run A ()).1).1 with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨out,Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left cost _) _) _) _⟩
  | true => exact ⟨rfl,le_rfl⟩

theorem Room.execution [Fintype F] {ε : ℝ} (w : Room n r m b) (L : UnitAlphabet.Letters F m)
    (rate : Rate R hq C (ε/2)) (pos : 0 < C) (he : 0 < ε) (ad : Admissible A) :
    BoundedBy (run A R hq L b) ((Complete.program L R hq).run A ()) := by
  let t := Split.compression A L
  obtain ⟨out,cost⟩ := (w.mono t.count_le).core t.reduced R hq rate pos he
    (t.admissible ad) (UnitAlphabet.reduced_limit L ad t)
  rw [Complete.program,Split.wrap_eval]
  dsimp only [run]
  rw [copy_view,Reindex.copy_run]
  unfold t at out cost
  rw [← Split.matrix_eq] at out cost
  unfold Split.index at out cost
  rw [out]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left cost _) _) _⟩

end UMP.UnitCost.ProbeCell
