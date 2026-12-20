import UMP.WallCrossMassPacket

/-! # Shared upper pages and the exact packet reader

The probe grade changes when a caller asks about a different terminal.
The shared transfer reads the one matrix with zero probe row and column.
Its stored book and the predecessor links do not depend on the query. -/
namespace UMP.Shell.Chain.Probe.Sweep.Adapt

abbrev Stepper (m : ℕ) := (ℕ → List (Links (Fin m))) → Next m
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f l : ℕ}

def shelf (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ)
    (h p l : ℕ) (op : Stepper m) :=
  let left := lower M g h p l
  let top := p+l-(h+1)
  let run := record (center g h) (op left)
  let trace := if h < p+l then run top else []
  (left,fun f =>
    if h < f ∧ f ≤ p+l then trace.drop (top-(f-(h+1))) else run (f-(h+1)))

theorem shelf_eq (op : Stepper m) (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (sa : a (test _) ≤ h) :
    (shelf M g h p l op).2 f =
      page a h (op (leftRows M g p)) (f-(h+1)) := by
  dsimp only [shelf,page]
  rw [lower_eq,same_center agree gs sa]
  split
  · have yes : h < p+l := by omega
    rw [ite_eq_left yes]
    exact record_drop (by omega)
  · rfl
end UMP.Shell.Chain.Probe.Sweep.Adapt

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i k : ℕ}

section
variable (s Z t j H prev ps)

abbrev WallStepper :=
  Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F →
    Sweep.Adapt.Stepper (table s Z t j H prev).length

def adaptTapes (op : WallStepper s Z t j H prev)
    (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) :=
  let h := t.tick H
  let g := recoveryGrade s Z t j H (2*h+1) (table s Z t j H prev)
  Sweep.Adapt.shelf M g h (beginAt s Z t j H) (limit s Z t j H) (op M)

def stepFor (op : WallStepper s Z t j H prev) :=
  let xs := table s Z t j H prev
  let M := ordinaryTable s Z t j H ps xs
  let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
  op M (Sweep.leftRows M g (beginAt s Z t j H))

theorem adapt_left (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F)
    (op : WallStepper s Z t j H prev) :
    (adaptTapes s Z t j H prev op M).1 = (sweepTapes s Z t j H prev M).1 := rfl

theorem adapt_right (op : WallStepper s Z t j H prev)
    (high : t.tick H < beginAt s Z t j H + k) :
    let xs := table s Z t j H prev
    let M := ordinaryTable s Z t j H ps xs
    let a := recoveryGrade s Z t j H k xs
    let p := beginAt s Z t j H
    let h := t.tick H
    (adaptTapes s Z t j H prev op M).2 (p+k) =
      Sweep.Adapt.page a h (stepFor s Z t j H prev ps op) (p+k-(h+1)) := by
  dsimp only [adaptTapes,stepFor]
  apply Sweep.Adapt.shelf_eq
  · rintro (u|u|(_|_)) ne
    · rfl
    · rfl
    · rfl
    · exact (ne rfl).elim
  · rw [Probe.test,recoveryGrade]
    omega
  · rw [Probe.test,recoveryGrade]
    omega

theorem adapt_read (op : WallStepper s Z t j H prev)
    (high : t.tick H < beginAt s Z t j H + (i+1))
    (es : List (Arc n r N F)) :
    let M := ordinaryTable s Z t j H ps (table s Z t j H prev)
    readSweep s Z t j H prev M (adaptTapes s Z t j H prev op M) i es =
      adaptiveSlim s Z t j H prev ps i (stepFor s Z t j H prev ps op) es := by
  dsimp only [readSweep]
  rw [adapt_right s Z t j H prev ps op high,adapt_left,
    sweep_left s Z t j H prev ps (i+1)]
  simp only [lookupArray_eq,offsets_eq]
  have eq := ordinaryTable_eq s Z t j H ps (table s Z t j H prev) (i+1)
  generalize stepFor s Z t j H prev ps op = w
  rw [eq]
  rfl

end
end UMP.HI.PhaseLink.Reduced.Static.Join
