import UMP.HIWallSchedule
import UMP.RootSweepMasks

/-! # Priced rectangular sweep on the computed wall records of one actual hit -/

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

def tiled (a : WallOutput s Z t j) (ps : List (Frozen.Pivot (Node n r N))) : Logged.Pass n r :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  cursorPass seed hu (p.matrix (gradedForm s Z t j ps)) a.vector
    (ceiling m) (staged m) p.start (tipBit s Z t j) j s Z

theorem tiled_eq (a : WallOutput s Z t j) :
    (a.tiled seed hu ps).run = (a.pass ps).run := by
  let := imposed (groupOrder s Z t j)
  exact cursorPass_run seed hu _ _ _ _ _ _ _ _ _

def charges (a : WallOutput s Z t j) (ps : List (Frozen.Pivot (Node n r N))) : ℕ × ℕ :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  let D := table (p.matrix (gradedForm s Z t j ps)) a.vector (ceiling m) (staged m)
  (readCharge seed hu p.start (tipBit s Z t j) j Z D,
    tensorCharge seed hu p.start (tipBit s Z t j) j Z D)

theorem Local.tiled_certified {a : WallOutput s Z t j}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ad : Admissible A) (w : a.Local (ds.map Step2.pivot)) :
    Logged.Certified h j (a.tiled seed hu (ds.map Step2.pivot)).run := by
  rw [tiled_eq]
  exact w.certified h good bound hit ad

/-- These are the actual delayed reads and the sum of product work, not
a charge for virtual updates to an unscaled cofactor table. -/
theorem Local.tiled_charge {a : WallOutput s Z t j} (rate : Rate seed hu B δ) (pos : 0 < B)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ad : Admissible A) (w : a.Local (ds.map Step2.pivot)) :
    let z := (a.tiled seed hu (ds.map Step2.pivot)).run
    let pay := a.charges seed hu (ds.map Step2.pivot)
    (pay.1 : ℝ) ≤ 3625*(2*n)*r*√(1+(z.gains:ℝ)) ∧
    (pay.2 : ℝ) ≤ 540*B*(4*(r:ℝ))^δ*(2*n)*r*√(1+(z.gains:ℝ)) := by
  let c := scheduleLog_contacts h good bound hit
  have levels := schedule_levels h good bound (scheduleLog_hit hit).1
  let m := a.lists (cutoff c)
  let := imposed (groupOrder s Z t j)
  have bases := w.bases c levels
  have reps := w.rays c
  let sites := bud_sites_general h good bound hit m
  have cap (i) : (ports c).start i + ceiling m i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le m i) _).trans (c.cutoff_cap i)
  let P := fun i => (Classical.choice (c.paid_side levels bases sites i true)).rescale
    (reps.extend i)
  let Q := fun i => (Classical.choice (c.paid_side levels bases sites i false)).rescale
    (reps.extend i)
  obtain ⟨law,grade,_⟩ := ports_law c
  have total := (tiledSweep_charge seed hu rate pos cap ad h.independent P Q
    grade law.skew Z).2
  rw [bases.genuine.table_extend] at total
  unfold charges tiled
  rw [cursorPass_run,← tiledPass_run seed hu]
  rw [readPorts_eq c,readCutoff_eq c]
  exact total

end WallOutput
end UMP.HI.PhaseLink.Reduced
