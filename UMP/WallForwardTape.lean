import UMP.WallForwardArcs

/-! # One sparse ordered tape for all terminal lengths

The two directories can use any supplied hash. The count is independent
of collision patterns because it bills dictionary operations, not their
implementation. One test is counted for every descriptor in the indexed
forward buckets, even for those with zero numerical value. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

local instance portEqForwardTape : DecidableEq (Records.Port n r N F) := portEq
variable [Hashable (Records.Port n r N F)]

section
variable (s Z t j H prev ps)

def forwardTape (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  if l = 0 then (⟨[(Probe.anchor _,Probe.anchor _)],[]⟩,0)
  else
    let z := Front.full (frontKey s Z t j H prev)
      (fun i => directed s Z t j H ps f (idx.get i).forward) g
      (beginAt s Z t j H) (t.tick H) l
    (z.1,z.2 + (∑ i ∈ range l, (idx.get i).forward.length) + (2*l+1) + (2*ys.length+2))

theorem forwardTape_le (f : Stream.Frame n r N F) :
    let l := limit s Z t j H
    (forwardTape s Z t j H prev ps f (prepare f l)).2 ≤
      12*(table s Z t j H prev).length +
        20*(l + f.pairs.length + f.spokes.length + f.links.length) := by
  intro l
  let idx := prepare f l
  let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
  let es := fun i => directed s Z t j H ps f (idx.get i).forward
  have all := forward_volume f l
  have edges : (∑ i ∈ range l, (es i).length) ≤ (∑ i ∈ range l, (idx.get i).forward.length) :=
    sum_le_sum fun i _ => directed_le _ _ _ _ _ _ _ _
  have b := Front.full_le (frontKey s Z t j H prev) es g (beginAt s Z t j H) (t.tick H) l
  dsimp only [forwardTape]
  dsimp only [idx,l,es,g] at *
  split <;> omega

def indexedLeft (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F)
    (q : Tape (Fin (table s Z t j H prev).length)) :=
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
  fun n => if n ≤ l then q.history.drop (l-n) else
    (forward M g (indexed g) (beginAt s Z t j H) n).history

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem forwardTape_eq :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let l := limit s Z t j H
    let xs := table s Z t j H prev
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    let M := memoTable s Z t j H log xs
    (forwardTape s Z t j H prev log f (prepare f l)).1 =
      forward M g (indexed g) (beginAt s Z t j H) l := by
  dsimp only [forwardTape]
  rw [memoTable_eq]
  split
  · next e => rw [e];rfl
  · exact Front.full_eq _ _ (fun _ hi u v => front_arc h good bound hit cut valid hi u v)

theorem indexedLeft_eq :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let l := limit s Z t j H
    let xs := table s Z t j H prev
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    let M := memoTable s Z t j H log xs
    indexedLeft s Z t j H prev M (forwardTape s Z t j H prev log f (prepare f l)).1 =
      Sweep.lower M g (t.tick H) (beginAt s Z t j H) l := by
  dsimp only
  have q := forwardTape_eq h good bound hit cut valid
  dsimp only at q
  rw [q,Sweep.lower_eq]
  funext n
  dsimp only [indexedLeft,Sweep.leftRows]
  split
  · exact history_drop ‹_›
  · rfl

end UMP.HI.PhaseLink.Reduced.Static.Join
