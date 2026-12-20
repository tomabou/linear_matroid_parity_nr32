import UMP.WallFrontPacket
import UMP.WallHighPacket
import UMP.WallPacketRun

/-! # Concrete forest packets for every wall of every logged hit

The lower sweep and the index of physical ends are shared at the wall.
The upper graph keeps all eligible rows and continuations. This constructor
closes the semantic obligation for the phase independently of sparsification.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

def make (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) : Packet.Make n r N F :=
  fun H prev f =>
    let routes := routeAt s Z t j H ps prev
    let idx := Stream.Bands.prepare f (limit s Z t j H)
    fun k =>
      let i := k - 1
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        let ends := (idx.get i).positions
        Visible.star s Z t j H prev ends (routes i ends)
      else highPacket s Z t j H prev ps i

theorem make_models (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y) :
    Packet.Models s Z t j (ds.map Step2.pivot) (make s Z t j (ds.map Step2.pivot)) := by
  intro H cut prev valid k pos cap
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change (if beginAt s Z t j H + (i+1) ≤ t.tick H then
      lowPacket s Z t j H (ds.map Step2.pivot) prev i
    else highPacket s Z t j H prev (ds.map Step2.pivot) i).Represents _ _ _ _ _ _ _ _
  split
  · exact low_represents h good bound hit cut valid cap ‹_›
  · exact high_represents h good bound hit cut valid cap (not_le.mp ‹_›)

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

def fullGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.make s Z t j ps

theorem fullGraph_models (A : PairMatrix F r n) : ModelsAtHits A (fullGraph F n r) := by
  intro s Z T a t ds x y lo hi h good rd hit
  exact Static.Join.make_models h good (Nat.le_add_right (2*n) r) hit

theorem fullGraph_required (A : PairMatrix F r n) :
    Required A (install (fullGraph F n r)) := ModelsAtHits.required (fullGraph_models A)

theorem fullGraph_onWalls (A : PairMatrix F r n) :
    OnWalls A (guard (install (fullGraph F n r))) := Required.onWalls (fullGraph_required A)

end UMP.HI.Face.Stair.Logged.Compact
