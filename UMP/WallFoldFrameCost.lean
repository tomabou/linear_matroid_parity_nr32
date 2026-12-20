import UMP.WallFoldFrame

/-! # The cost of all grades of one frame -/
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

open Shell.Chain.Probe
attribute [local instance] fiberHash

private theorem aggregate {m l u a v w b : ℕ}
    (pos : l ≠ 0) (hi : l ≤ 2*j) (top : u ≤ l)
    (front : v ≤ 12*m + 20*(l+a))
    (flags : w ≤ 20*a + 6*(2*m+2)*u)
    (book : b ≤ (3+34*u)*(2*m+2)+312*a) :
    v+w+b+2*a+u ≤ (27+160*j)*(m+l)+354*a := by
  have main : (3+40*u)*(2*m+2) ≤ (3+80*j)*(2*(m+l)) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ (3+40*u)*(2*m+2)+21*(m+l)+354*a := by
      nlinarith only [front,flags,book,top,Nat.zero_le m]
    _ ≤ (3+80*j)*(2*(m+l))+21*(m+l)+354*a :=
      Nat.add_le_add (Nat.add_le_add main le_rfl) le_rfl
    _ = _ := by ring

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem foldedBatch_le :
    let log := ds.map Step2.pivot
    let f := Stream.frame s Z t j H prev
    (foldedBatch s Z t j H prev log f).2 ≤
      (27+160*j)*(f.records.length+limit s Z t j H) +
        354*(f.pairs.length+f.spokes.length+f.links.length) := by
  intro log f
  let l := limit s Z t j H
  let idx := prepare f l
  let b := t.tick H
  let p := beginAt s Z t j H
  let top := p+l-(b+1)
  let ys := table s Z t j H prev
  let M := memoTable s Z t j H log ys
  let g := recoveryGrade s Z t j H (2*b+1) ys
  let left := Sweep.lower M g b p l
  let live := flagTape s Z t j H prev log f idx left top
  have hi : l ≤ 2*j := by
    have c := logged_tick_lt h good bound hit cut
    have w := limit_clock (scheduleLog_contacts h good bound hit) good bound hit cut
    unfold l; omega
  have up : top ≤ l := by
    have le : p ≤ b := (recovery_layout h good bound hit cut valid
      (xs := ys) (fun _ m => m) (k := l) le_rfl).ph
    unfold top; omega
  have a := forwardTape_le s Z t j H prev log f
  have w := flagTape_le h good bound hit cut valid
  have u := (upper_total h good bound hit cut valid live.1 top).2
  dsimp only [foldedBatch]
  split
  · exact Nat.zero_le _
  · next pos =>
    dsimp only [foldedTapes]
    rw [arcs_length,indexedLeft_eq h good bound hit cut valid]
    have forward : (forwardTape s Z t j H prev log f idx).2 ≤
        12*ys.length + 20*(l+(f.pairs.length+f.spokes.length+f.links.length)) := by
      simpa only [Nat.add_assoc] using a
    exact aggregate pos hi up forward w u

end UMP.HI.PhaseLink.Reduced.Static.Join
