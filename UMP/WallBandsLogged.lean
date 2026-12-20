import UMP.WallBandsArchive
import UMP.WallRecoverMain

/-! # Pricing the actual sweep pages on a logged hit

The diagnostic mass counts physical entries before grouping equal
ports. It occurs in the bound only. The counted algorithm does not
compute it. The control and address instructions, forming dense input
supports, and the forward part of the scan are not priced here.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

section
variable (s Z t j H prev ps)

def physicalMass :=
  Sweep.mass (ordinaryTable s Z t j H ps (table s Z t j H prev))

def paidBatch (f : Stream.Frame n r N F) :=
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let M := memoTable s Z t j H ps ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  let z := Sweep.chargedShelf M g (t.tick H) (beginAt s Z t j H) l
  let upper := readSweep s Z t j H prev M z.1
  let left := z.1.1 l
  let idx := prepare f l
  let out := (List.range l).map fun i =>
    let b := idx.get i
    if beginAt s Z t j H + (i+1) ≤ t.tick H then
      Visible.star s Z t j H prev b.positions
        (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
    else upper i b.entries
  (out,z.2)

theorem erase_paid (f : Stream.Frame n r N F) :
    (paidBatch s Z t j H prev ps f).1 =
      Stream.Prune.batch s Z t j (sharedSweep s Z t j ps) H prev f := by
  simp only [paidBatch,Sweep.erase_chargedShelf]
  rfl

theorem paid_length (f : Stream.Frame n r N F) :
    (paidBatch s Z t j H prev ps f).1.length = limit s Z t j H := by
  rw [erase_paid,Stream.Prune.batch,List.length_map,List.length_range]

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem paid_le (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (f : Stream.Frame n r N F) :
    let log := ds.map Step2.pivot
    (paidBatch s Z t j H prev log f).2 ≤
      (7+90*j)*(2*(table s Z t j H prev).length+2*limit s Z t j H) +
        132 * physicalMass s Z t j H prev log := by
  let log := ds.map Step2.pivot
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let M := ordinaryTable s Z t j H log ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  let a := recoveryGrade s Z t j H l ys
  have inside : ∀ w ∈ ys, w ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid inside (k := l) le_rfl
  have tight := expandedTest_complementary h good bound hit cut valid inside l 0
  rw [← ordinaryTable_eq] at tight
  have agree : ∀ u, u ≠ test _ → g u = a u := fun u ne => grade_off _ ne
  have gs : g (test _) ≤ t.tick H := by simp [g,Probe.test,recoveryGrade]
  have cost := Sweep.shelf_bound L tight agree gs (ordinary_row s Z t j H log ys)
    (ordinary_col s Z t j H log ys)
  have lim : l ≤ 2*j := by
    have time := logged_tick_lt h good bound hit cut
    have b := limit_clock (scheduleLog_contacts h good bound hit) good bound hit cut
    unfold l
    omega
  simp only [paidBatch,memoTable_eq]
  by_cases zero : l = 0
  · have skip : ¬t.tick H < beginAt s Z t j H + l := by have := L.ph;omega
    change (Sweep.chargedShelf M g (t.tick H) (beginAt s Z t j H) l).2 ≤ _
    simp [Sweep.chargedShelf,skip,Sweep.size]
  · refine cost.trans (Nat.add_le_add ?_ le_rfl)
    change (7 + 45*l)*(2*ys.length+2) ≤ (7+90*j)*(2*ys.length+2*l)
    exact Nat.mul_le_mul (by omega) (by omega)

end UMP.HI.PhaseLink.Reduced.Static.Join
