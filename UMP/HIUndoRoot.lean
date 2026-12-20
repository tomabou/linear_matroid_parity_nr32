import UMP.HIWallSweep
import UMP.CostHIFreeze

/-! # Use the same frozen array at the root and in the wall pass

Only the numerical form comes from the normalized state. Port names,
row counts and stage bounds use the original metadata. No undo pivot
list is supplied to either root computation.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open Face.Stair Face.Stair.Layout Root.UnitStep.Stack
open Real
variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}
variable {u v : ℕ} (seed : Rect.Seed F u v) (hu : 2 ≤ u) {δ B : ℝ}

namespace WallOutput

def frozenTiled (a : WallOutput s Z t j) (ready : State (Node n r N) F) : Logged.Pass n r :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  cursorPass seed hu (p.matrix (gradedForm s Z ready j [])) a.vector
    (ceiling m) (staged m) p.start (tipBit s Z t j) j s Z

def frozenCharges (a : WallOutput s Z t j) (ready : State (Node n r N) F) : ℕ × ℕ :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  let D := table (p.matrix (gradedForm s Z ready j [])) a.vector (ceiling m) (staged m)
  (readCharge seed hu p.start (tipBit s Z t j) j Z D,
    tensorCharge seed hu p.start (tipBit s Z t j) j Z D)


omit [DecidableEq F] in
theorem frozen_grade (ps : List (Frozen.Pivot (Node n r N))) :
    gradedForm s Z (Schur.freeze s Z t j ps) j [] = gradedForm s Z t j ps := by
  rw [Schur.freeze_eq]
  rfl

theorem frozenTiled_eq (a : WallOutput s Z t j) (ps : List (Frozen.Pivot (Node n r N))) :
    a.frozenTiled seed hu (Schur.freeze s Z t j ps) = a.tiled seed hu ps := by
  unfold frozenTiled tiled
  rw [frozen_grade]

theorem frozenCharges_eq (a : WallOutput s Z t j) (ps : List (Frozen.Pivot (Node n r N))) :
    a.frozenCharges seed hu (Schur.freeze s Z t j ps) = a.charges seed hu ps := by
  unfold frozenCharges charges
  rw [frozen_grade]

end WallOutput
end UMP.HI.PhaseLink.Reduced
