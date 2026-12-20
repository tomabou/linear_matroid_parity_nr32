import UMP.WallForwardTape
import UMP.WallForwardSignal
import UMP.WallFoldStep

/-! # Live masks at all complementary grades from the same forward table

A complete mask is stored in a direct position array. The transfer
counter includes overwrites, empty target queries and all directed
descriptors in the complementary buckets, including zero entries. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}
local instance portEqForwardFlags : DecidableEq (Records.Port n r N F) := portEq
variable [Hashable (Records.Port n r N F)]

section
variable (s Z t j H prev ps)

def maskAt (f : Stream.Frame n r N F) (idx : Index n r N F)
    (left : ℕ → List (Links (Fin (table s Z t j H prev).length))) (i : ℕ) :=
  let b := Front.back (t.tick H) (beginAt s Z t j H) i
  let ys := ((left b).headD []).map Prod.fst
  let es := (idx.get b).forward
  let w := Front.signal (frontKey s Z t j H prev) (directed s Z t j H ps f es) ys
  (w.1,w.2+es.length)

def flagTape (f : Stream.Frame n r N F) (idx : Index n r N F)
    (left : ℕ → List (Links (Fin (table s Z t j H prev).length))) (l : ℕ) :=
  let h := t.tick H
  let g := recoveryGrade s Z t j H (2*h+1) (table s Z t j H prev)
  let a := Array.ofFn fun i : Fin l => maskAt s Z t j H prev ps f idx left i.val
  let read := fun u =>
    if h < u ∧ u ≤ h+l then
      (a[u-(h+1)]?.getD (fun _ => false,0)).1
    else Sweep.foldLive (memoTable s Z t j H ps (table s Z t j H prev))
      g h (beginAt s Z t j H) left u
  (read,∑ i : Fin l, (a[i.val]'(by simp [a])).2)

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem maskAt_eq
    (left : ℕ → List (Links (Fin (table s Z t j H prev).length)))
    {i : ℕ} (hi : i < beginAt s Z t j H + limit s Z t j H - (t.tick H+1)) :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let p := beginAt s Z t j H
    let b := t.tick H
    let xs := table s Z t j H prev
    let M := memoTable s Z t j H log xs
    let g := recoveryGrade s Z t j H (2*b+1) xs
    (maskAt s Z t j H prev log f (prepare f (limit s Z t j H)) left i).1 =
      Sweep.foldLive M g b p left (b+1+i) := by
  intro f log p b xs M g
  have step := recovery_layout (xs := xs) h good bound hit cut valid (fun _ m => m)
    (k := limit s Z t j H) le_rfl
  have cap : p + limit s Z t j H ≤ 2*b+1-p := step.cap
  change i < p + limit s Z t j H - (b+1) at hi
  have lo : p + Front.back b p i = 2*b+1-(b+1+i+1) := by unfold Front.back;omega
  have room : Front.back b p i < limit s Z t j H := by unfold Front.back;omega
  funext x
  apply Bool.eq_iff_iff.mpr
  dsimp only [maskAt,Sweep.foldLive,Sweep.flags]
  rw [Front.signal_iff,List.any_eq_true]
  have spec (u : PointAt s Z t j H prev) := front_arc h good bound hit cut valid room u x
  dsimp only at spec
  change (∃ y ∈ ((left (Front.back b p i)).headD []).map Prod.fst, _) ↔ _
  simp only [List.mem_filter,decide_eq_true_eq]
  dsimp only [M]
  rw [memoTable_eq]
  have off (u : PointAt s Z t j H prev)
      (nz : ordinaryTable s Z t j H log xs u x ≠ 0) : u ≠ test _ := by
    rintro rfl
    exact nz (ordinary_row _ _ _ _ _ _ _ _)
  constructor
  · rintro ⟨u,mu,mem⟩
    obtain ⟨gu,nz⟩ := (spec u).mp mem
    refine ⟨u,⟨mu,?_,off u nz⟩,nz⟩
    exact gu.trans lo
  · rintro ⟨u,⟨mu,gu,_⟩,nz⟩
    exact ⟨u,mu,(spec u).mpr ⟨gu.trans lo.symm,nz⟩⟩

theorem flagTape_eq
    (left : ℕ → List (Links (Fin (table s Z t j H prev).length))) :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let p := beginAt s Z t j H
    let b := t.tick H
    let xs := table s Z t j H prev
    let M := memoTable s Z t j H log xs
    let g := recoveryGrade s Z t j H (2*b+1) xs
    let l := limit s Z t j H
    (flagTape s Z t j H prev log f (prepare f l) left (p+l-(b+1))).1 =
      Sweep.foldLive M g b p left := by
  intro f log p b xs M g l
  funext u
  dsimp only [flagTape]
  split
  · next hu =>
    change b < u ∧ u ≤ b+(p+l-(b+1)) at hu
    have hi : u-(b+1) < p+l-(b+1) := by omega
    rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hi),
      Array.getElem_ofFn,Option.getD_some]
    have eq := maskAt_eq h good bound hit cut valid left hi
    dsimp only at eq
    rw [eq]
    rw [show t.tick H + 1 + (u - (t.tick H + 1)) = u by change b+1+(u-(b+1)) = u;omega]
  · rfl

omit h good bound hit cut valid in
theorem maskAt_le (f : Stream.Frame n r N F) (idx : Index n r N F)
    (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) (i : ℕ) :
    let p := beginAt s Z t j H
    let b := t.tick H
    let xs := table s Z t j H prev
    let g := recoveryGrade s Z t j H (2*b+1) xs
    let left := Sweep.lower M g b p (limit s Z t j H)
    (maskAt s Z t j H prev ps f idx left i).2 ≤
      10*(idx.get (Front.back b p i)).forward.length + 6*(2*xs.length+2) := by
  intro p b xs g left
  let k := Front.back b p i
  let es := (idx.get k).forward
  let ys := ((left k).headD []).map Prod.fst
  have a := Front.signal_le (frontKey s Z t j H prev) (directed s Z t j H ps f es) ys
  have c := directed_le s Z t j H ps f es
  have e : ys.length ≤ 2*xs.length+2 := by
    dsimp only [ys,left]
    rw [Sweep.lower_eq]
    exact Front.rows_le M g p k
  change (Front.signal (frontKey s Z t j H prev) (directed s Z t j H ps f es) ys).2 +
    es.length ≤ 10*es.length + 6*(2*xs.length+2)
  dsimp only [xs] at *
  omega

theorem flagTape_le :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let p := beginAt s Z t j H
    let b := t.tick H
    let xs := table s Z t j H prev
    let M := memoTable s Z t j H log xs
    let g := recoveryGrade s Z t j H (2*b+1) xs
    let l := limit s Z t j H
    let left := Sweep.lower M g b p l
    (flagTape s Z t j H prev log f (prepare f l) left (p+l-(b+1))).2 ≤
      20*(f.pairs.length + f.spokes.length + f.links.length) +
        6*(2*xs.length+2)*(p+l-(b+1)) := by
  intro f log p b xs M g l left
  let len := p+l-(b+1)
  let idx := prepare f l
  let q := fun i => (idx.get i).forward.length
  have step := recovery_layout (xs := xs) h good bound hit cut valid (fun _ m => m)
    (k := limit s Z t j H) le_rfl
  have cap : p+l ≤ 2*b+1-p := step.cap
  have paid : (∑ i : Fin len, q (Front.back b p i)) ≤
      2*(f.pairs.length + f.spokes.length + f.links.length) :=
    (Front.reverse_bound b p l cap q).trans (forward_volume f l)
  simp only [flagTape,Array.getElem_ofFn]
  refine le_trans (b := ∑ i : Fin len, (10*q (Front.back b p i) + 6*(2*xs.length+2)))
    (sum_le_sum fun i _ => maskAt_le (ps := log) f idx M i.val) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_comm len]
  dsimp only [len] at *
  omega

end UMP.HI.PhaseLink.Reduced.Static.Join
