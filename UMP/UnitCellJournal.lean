import UMP.UnitCellCatalog

/-! # Journal format is independent of the rank and of the input masks -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open HI.Meter

def ThinLog (m : Memory V F) := ∃ ds : List (Step2 V × V), m.log = ds.map thin

def Keeps (g : Memory V F → Scored (Memory V F) V) :=
  ∀ m, ThinLog m → ThinLog (g m).1.state

namespace Keeps
variable {f g : Memory V F → Scored (Memory V F) V}

omit [Field F] [DecidableEq F] in
theorem add (h : Keeps f) (w : ℕ) : Keeps (fun m => toll w (f m)) := h

omit [Field F] [DecidableEq F] in
theorem seq (p : Keeps f) (q : Keeps g) : Keeps (fun m => Meter.seq (f m) g) := by
  intro m h
  have := p m h
  dsimp only
  generalize f m = z at this ⊢
  obtain ⟨z,c⟩ := z
  cases z with
  | done y => exact q y this
  | hit => exact this

variable {h : ℕ → Memory V F → Scored (Memory V F) V}

omit [Field F] [DecidableEq F] in
theorem full (p : ∀ i, Keeps (h i)) (k : ℕ) : Keeps (Meter.full h k) := by
  induction k with
  | zero => exact fun _ t => t
  | succ k ih => exact ih.seq (p k)

omit [Field F] [DecidableEq F] in
theorem short (lim : Memory V F → ℕ) (p : ∀ i, Keeps (h i)) (k i : ℕ) :
    Keeps (Meter.short lim h k i) := by
  induction k generalizing i with
  | zero => exact fun _ t => t
  | succ k ih =>
    intro m t
    rw [Meter.short]
    split
    · exact (p i).seq (ih (i+1)) m t
    · exact t

variable [DecidableEq V] (p : UnitSearch.Input V) (k a : ℕ)

theorem act {m : Memory V F} (t : ThinLog m) (w : Act V) :
    ThinLog (applyAct m w).1.state := by
  unfold applyAct
  split
  · exact t
  · rename_i d b _
    obtain ⟨ds,log⟩ := t
    refine ⟨(d,b)::ds,?_⟩
    exact congrArg (thin (d,b) :: ·) log

theorem lower (i j : ℕ) : Keeps (F:=F) (lowerCell p k i j) := by
  intro m t
  unfold lowerCell
  split
  · split
    · exact act t _
    · exact t
  · exact t

theorem upper (i j : ℕ) : Keeps (F:=F) (upperCell p k a i j) := by
  intro m t
  unfold upperCell
  split
  · split
    · split
      · exact act t _
      · exact t
    · exact t
  · exact t

theorem rows : Keeps (F:=F) (runLower p k) := by
  unfold runLower
  apply Keeps.add
  apply Keeps.short
  intro i
  apply Keeps.add
  exact Keeps.short _ (lower p k i) _ _

theorem bucket : Keeps (F:=F) (runBucket p k a) := by
  unfold runBucket
  apply Keeps.add
  apply Keeps.short
  intro i
  apply Keeps.add
  exact Keeps.short _ (upper p k a i) _ _

theorem round : Keeps (F:=F) (runRound p k) :=
  ((rows p k).seq ((Keeps.full (fun i => bucket p k (k+1+i)) (k+1)).add _)).seq
    (fun _ t => t)

end Keeps

theorem launch_log (T : Stored.Packed F s Z) (k : ℕ) : ThinLog (launch T k).1.state := by
  rw [launch_eq]
  exact (Keeps.full (Keeps.round (shape (bits s) (bits Z) (2*n+r))) k)
    (Memory.start _ (origin T (2*n+r))) ⟨[],rfl⟩

end UMP.UnitCost.ProbeCell
