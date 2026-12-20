import UMP.WallCrossMassMake
import UMP.WallFoldStep
import UMP.WallFoldKey

/-! # Transfer by port classes on actual positive cuts

The path reconstructed after folding can be different from the path
chosen with physical rows.  Each kept link has its own stored pair of
physical endpoints and its own nonzero minor on the preceding page. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

local instance portEqFoldOp : DecidableEq (Records.Port n r N F) := portEq

section
variable (s Z t j H prev ps)

def foldOp : Operators s Z t j := fun H prev M left i =>
  let h := t.tick H
  let g := recoveryGrade s Z t j H (2*h+1) (table s Z t j H prev)
  Sweep.foldStep (foldKey s Z t j H prev) M g h (beginAt s Z t j H) left (h+1+i)

def foldTapes (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) :=
  adaptTapes s Z t j H prev (foldOp s Z t j H prev) M

def foldSweep : Packet.Make n r N F := adaptSweep s Z t j ps (foldOp s Z t j)

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)

include h good bound hit in
theorem foldSweep_steps (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (cap : k ≤ limit s Z t j H) (high : t.tick H < beginAt s Z t j H + k) :
    Sweep.ValidSteps
      (expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k 0)
      (recoveryGrade s Z t j H k (table s Z t j H prev))
      (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H + k)
      (stepFor s Z t j H prev (ds.map Step2.pivot) (foldOp s Z t j H prev)) := by
  let log := ds.map Step2.pivot
  let xs := table s Z t j H prev
  let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
  let a := recoveryGrade s Z t j H k xs
  have inside : ∀ w ∈ xs, w ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid inside cap
  have tight := expandedTest_complementary h good bound hit cut valid inside k 0
  have agree : ∀ w, w ≠ Probe.test _ → g w = a w := by
    rintro (u|u|(_|_)) ne
    · rfl
    · rfl
    · rfl
    · exact (ne rfl).elim
  have gs : g (Probe.test _) ≤ t.tick H := by
    dsimp only [g,Probe.test,recoveryGrade]
    omega
  have sa : a (Probe.test _) ≤ t.tick H := by
    dsimp only [a,Probe.test,recoveryGrade]
    omega
  rw [← ordinaryTable_eq] at tight ⊢
  intro i hi l prior
  exact Sweep.foldStep_spec L tight agree gs sa
    (ordinary_row s Z t j H log xs) (ordinary_col s Z t j H log xs)
    (foldKey_same h good bound hit cut valid) (by omega) hi l prior

include h good bound hit in
theorem foldSweep_models :
    Packet.Models s Z t j (ds.map Step2.pivot) (foldSweep s Z t j (ds.map Step2.pivot)) :=
  adaptSweep_models h good bound hit (foldOp s Z t j) fun _ cut _ valid _ cap high =>
    foldSweep_steps h good bound hit cut valid cap high

theorem foldSweep_sparse :
    Stream.Prune.Sparse s Z t j ps (foldSweep s Z t j ps) :=
  adaptSweep_sparse (foldOp s Z t j)

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open PhaseLink.Reduced

def foldGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.foldSweep s Z t j ps

open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

theorem foldGraph_models (A : PairMatrix F r n) : ModelsAtHits A (foldGraph F n r) := by
  intro s Z T a t ds x y lo hi h good rd hit
  exact Static.Join.foldSweep_models h good (Nat.le_add_right (2*n) r) hit

theorem foldGraph_required (A : PairMatrix F r n) :
    Required A (install (foldGraph F n r)) := ModelsAtHits.required (foldGraph_models A)

theorem foldGraph_onWalls (A : PairMatrix F r n) :
    OnWalls A (guard (install (foldGraph F n r))) := Required.onWalls (foldGraph_required A)

end UMP.HI.Face.Stair.Logged.Compact

namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse Layers
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}


theorem foldSweep_volume (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    (survey s Z t j (Join.foldSweep s Z t j (ds.map Step2.pivot))).2 ≤ 450 * (n*r) :=
  (certified (Join.foldSweep_models h good bound hit) Join.foldSweep_sparse
    h good bound hit lo short).2.2

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
