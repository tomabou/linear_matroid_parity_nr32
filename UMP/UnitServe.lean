import UMP.UnitMenu

/-!
# A shared pair of passes for the whole menu

For a positive length bound, the two histories are built once. For a
zero bound no history is required. The scalar scan allowance includes
the physical axis scans, preparation of the predecessor directories,
direct positions and projection tables, and the scans of the unpruned
upper edges. Raw input and output volumes are charged separately.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream
attribute [local instance] Join.fiberEq Join.fiberHash
variable [DecidableEq F]

/-- The front, back and recovery menu share one numerical directory.
Its entries contain the stored scalar values, not a recipe for computing
them again for every pair of physical positions. -/
def serveM (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (m : ℕ) :=
  let l := (B.info p).room
  if l = 0 then ([],0) else
    let f := read B D p m
    let es := arcs B D p
    let M := matrix B D p f es
    let z := UnitWall.sheets B D p f es M
    let all := menuWith B D p m z f es M
    ((List.range l).map all,z.price l)

theorem serveM_eq (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (m : ℕ) :
    serveM B D p m =
      (let l := (B.info p).room
       if l = 0 then ([],0) else
         let z := histories B D p m
         let all := menu B D p m z
         ((List.range l).map all,z.price l)) := rfl

def serve (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  serveM B D p (tickets B D p).length

namespace Here
variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem served :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let v := Join.finalBatch s Z t j H prev (ds.map Step2.pivot) f
    let r := explain s Z t j H prev B.atlas D
    let l := limit s Z t j H
    (serve B D p).1.map (fun g => g.display r) = v.1 ∧
    (serve B D p).2 ≤ 50000*((l+1)*(2*f.records.length+2)+v.2) := by
  rw [serve,w.width]
  simp only [serveM_eq,w.room,Join.finalBatch]
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  refine ⟨?_,w.estimate h good big hit⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply]
  split
  · next lo => exact w.menu_low h good big hit lo
  · next up => exact w.menu_high h good big hit (List.mem_range.mp hi) (lt_of_not_ge up)

theorem served_eq :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let r := explain s Z t j H prev B.atlas D
    (serve B D p).1.map (fun g => g.display r) =
      Prune.batch s Z t j (Join.foldSweep s Z t j (ds.map Step2.pivot)) H prev f :=
  (w.served h good big hit).1.trans (Join.finalBatch_spec h good big hit w.cut w.ready).1

theorem length : (serve B D p).1.length = limit s Z t j (B.atlas.set p) := by
  have eq := congrArg List.length (w.served_eq h good big hit)
  simpa only [Prune.batch,List.length_map,List.length_range] using eq

end Here
end UMP.UnitWall
