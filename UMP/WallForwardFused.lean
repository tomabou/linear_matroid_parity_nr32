import UMP.WallForwardPool
import UMP.WallForwardFlags

/-! # Fused direct scan for both interfaces of an actual wall

One dictionary resolves the physical record keys and descriptor
endpoints. After that conversion all source consumption, witness
selection and flag queries use direct position or bucket addresses.
The counter covers directory operations, not hashing or key generation. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

local instance portEqForwardFused : DecidableEq (Records.Port n r N F) := portEq
variable [Hashable (Records.Port n r N F)]

section
variable (s Z t j H prev ps)

def fusedPass (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let xs := table s Z t j H prev
  let p := beginAt s Z t j H
  let b := t.tick H
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*b+1) xs
  let route := fun i => directed s Z t j H ps f (idx.get i).forward
  Front.pool (frontKey s Z t j H prev) route g p b l

def fusedFront (f : Stream.Frame n r N F) (idx : Index n r N F) :=
  let xs := table s Z t j H prev
  let M := memoTable s Z t j H ps xs
  let p := beginAt s Z t j H
  let b := t.tick H
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*b+1) xs
  let z := fusedPass s Z t j H prev ps f idx
  let left := indexedLeft s Z t j H prev M z.tape
  let live := fun u =>
    if b < u ∧ u < p+l then
      z.masks[Front.back b p (u-(b+1))]?.getD (fun _ => false)
    else Sweep.foldLive M g b p left u
  ((left,live),z.events + 4*(2*xs.length+2) + (2*l+1) +
    3*(∑ i ∈ range l, (idx.get i).forward.length))

theorem fusedFront_le (f : Stream.Frame n r N F) :
    let l := limit s Z t j H
    let v := 2*(table s Z t j H prev).length+2
    (fusedFront s Z t j H prev ps f (prepare f l)).2 ≤
      4 + 9*v + (2*v+5)*l + 12*(f.pairs.length+f.spokes.length+f.links.length) := by
  intro l v
  let idx := prepare f l
  let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
  let es := fun i => directed s Z t j H ps f (idx.get i).forward
  have eq := Front.pool_bound (frontKey s Z t j H prev) es g (beginAt s Z t j H) (t.tick H) l
  have cap := forward_volume f l
  have small : (∑ i ∈ range l, (es i).length) ≤ (∑ i ∈ range l, (idx.get i).forward.length) :=
    sum_le_sum fun i _ => directed_le _ _ _ _ _ _ _ _
  dsimp only [Front.steps] at eq
  dsimp only [fusedFront,fusedPass]
  dsimp only [v,idx,g,es,l] at *
  omega

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem fused_tape :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let l := limit s Z t j H
    let xs := table s Z t j H prev
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    let M := memoTable s Z t j H log xs
    (fusedPass s Z t j H prev log f (prepare f l)).tape =
      forward M g (indexed g) (beginAt s Z t j H) l := by
  dsimp only [fusedPass]
  rw [memoTable_eq,Front.pool_tape]
  exact Front.full_eq _ _ (fun _ hi u v => front_arc h good bound hit cut valid hi u v)

theorem fused_live
    {i : ℕ} (hi : i < beginAt s Z t j H + limit s Z t j H - (t.tick H+1)) :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let p := beginAt s Z t j H
    let b := t.tick H
    let l := limit s Z t j H
    let xs := table s Z t j H prev
    let M := memoTable s Z t j H log xs
    let g := recoveryGrade s Z t j H (2*b+1) xs
    let left := Sweep.lower M g b p l
    (fusedPass s Z t j H prev log f (prepare f l)).masks[Front.back b p i]? =
      some (Sweep.foldLive M g b p left (b+1+i)) := by
  intro f log p b l xs M g left
  let idx := prepare f l
  let key := frontKey s Z t j H prev
  let es := fun i => directed s Z t j H log f (idx.get i).forward
  let r := Front.back b p i
  change i < p+l-(b+1) at hi
  have ph : p ≤ b := (recovery_layout (xs := xs) h good bound hit cut valid
    (fun _ m => m) (k := limit s Z t j H) le_rfl).ph
  have room : r < l := by unfold r Front.back;omega
  have eq := maskAt_eq h good bound hit cut valid left hi
  dsimp only at eq
  let ids := Scatter.ids (Scatter.index g p b l) p b l
  have next : (Front.walk key es ids p r).1 = forward M g (indexed g) p r := by
    dsimp only [M,ids]
    rw [memoTable_eq,← Scatter.forward_eq (h := b) room.le]
    exact Front.walk_eq _ _ _ _ _ (fun _ le u v =>
      front_arc h good bound hit cut valid (le.trans room) u v)
  have q := Front.pool_mask key es g p b l room
  dsimp only at q
  change _ = some (Front.signal key (es r)
    ((Front.walk key es ids p r).1.now.map Prod.fst)).1 at q
  rw [next] at q
  refine q.trans ?_
  change _ = some (Sweep.foldLive M g b p left (b+1+i))
  change (maskAt s Z t j H prev log f idx left i).1 = _ at eq
  rw [← eq]
  dsimp only [maskAt,left]
  rw [Sweep.lower_eq]
  rfl

theorem fusedFront_eq :
    let f := Stream.frame s Z t j H prev
    let log := ds.map Step2.pivot
    let p := beginAt s Z t j H
    let b := t.tick H
    let l := limit s Z t j H
    let xs := table s Z t j H prev
    let M := memoTable s Z t j H log xs
    let g := recoveryGrade s Z t j H (2*b+1) xs
    let left := Sweep.lower M g b p l
    (fusedFront s Z t j H prev log f (prepare f l)).1 =
      (left,Sweep.foldLive M g b p left) := by
  intro f log p b l xs M g left
  have q := fused_tape h good bound hit cut valid
  have old := forwardTape_eq h good bound hit cut valid
  have pass := indexedLeft_eq h good bound hit cut valid
  dsimp only at q old pass
  dsimp only [fusedFront]
  rw [q,← old,pass]
  refine Prod.ext rfl ?_
  funext u
  dsimp only
  split
  · next e =>
    change b < u ∧ u < p+l at e
    have hi : u-(b+1) < p+l-(b+1) := by omega
    have w := fused_live h good bound hit cut valid hi
    dsimp only at w
    rw [w,Option.getD_some]
    rw [show t.tick H + 1 + (u - (t.tick H + 1)) = u by change b+1+(u-(b+1)) = u;omega]
  · rfl

end UMP.HI.PhaseLink.Reduced.Static.Join
