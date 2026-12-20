import UMP.WallFoldPrice
import UMP.WallWireMassReal
import UMP.WallFiberBook
import UMP.WallCrossMassFold

/-! # A per-wall bound that prices the sparse indices and every upper page

The live flags may depend on the physical position. No multiplicity term
from the old all-positions transfer appears on the right. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

open Probe.Sweep
local instance eqFoldBook : DecidableEq (Records.Port n r N F) := portEq

theorem upper_total (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    let log := ds.map Step2.pivot
    let ys := table s Z t j H prev
    let M := memoTable s Z t j H log ys
    let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
    let a := indexedBook s Z t j H prev log live l
    let f := Stream.frame s Z t j H prev
    a.1.1 = record (center g (t.tick H))
      (foldedNext (foldKey s Z t j H prev) M g (t.tick H) live) l ∧
    a.2+a.1.2+size a.1.1 ≤ (3+34*l)*(2*ys.length+2) +
      312*(f.pairs.length+f.spokes.length+f.links.length) := by
  intro log ys M g a f
  let B := ordinaryTable s Z t j H log ys
  let next := foldedNext (foldKey s Z t j H prev) B g (t.tick H) live
  obtain ⟨eq,cost⟩ := indexedBook_spec h good bound hit cut valid live l
  change a.1 = book (center g (t.tick H)) next l at eq
  constructor
  · dsimp only [M]
    rw [memoTable_eq,eq,erase_book]
  · have price := folded_book (foldKey_same h good bound hit cut valid) g (t.tick H) live l
    have mass := foldEntries_le h good bound hit cut valid l live
    have pay := price.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ mass))
    change a.2 ≤ 6*l*(2*ys.length+2) +
      48*(f.pairs.length+f.spokes.length+f.links.length) at cost
    rw [eq]
    refine (Nat.add_assoc _ _ _).le.trans ?_
    refine (Nat.add_le_add cost ((Nat.le_add_right _ _).trans pay)).trans ?_
    dsimp only [ys,f]
    exact le_of_eq (by ring)

end UMP.HI.PhaseLink.Reduced.Static.Join
