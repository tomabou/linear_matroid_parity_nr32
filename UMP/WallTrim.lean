import UMP.WallSparseCols
import UMP.WallConcrete

/-! # A single scattered index per wall, pruned packets per length

The upper graph discards duplicate reached rows and uses one list of
directed descriptors for the requested grade. The forest is selected
before the traversal that supplies the panel.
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
open Stream.Bands


section
variable (s Z t j H prev ps i)

def slim (es : List (Arc n r N F)) :=
  (pruned s Z t j H prev ps i (uniqueRows s Z t j H prev ps i)
    (packedCols s Z t j H prev ps i es)).2

def trim : Packet.Make n r N F :=
  fun H prev f =>
    let routes := routeAt s Z t j H ps prev
    let idx := prepare f (limit s Z t j H)
    fun k =>
      let i := k - 1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions (routes i b.positions)
      else slim s Z t j H prev ps i b.entries

end

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open PhaseLink.Reduced

def trimGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.trim s Z t j ps

end UMP.HI.Face.Stair.Logged.Compact
