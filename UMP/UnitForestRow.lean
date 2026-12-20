import UMP.UnitArrayPick
import UMP.UnitGraphPaths
import UMP.UnitDecoded

/-!
# A sparse forest and one row of the bank

The directory of row numbers is built once from the stored keys.
Both searches use the same lists. A recovered pick reads the two
columns and two endpoint vectors. Its path requires at most one front
and one rear chain of length at most the wall limit. Charge that limit
for every pick, including the cost of the two decoding passes.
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
open Shell.TreeBasis HI.Face.Stair.Layout Stream
variable [DecidableEq F]

namespace Graph
variable (g : Graph n r N F)

def chosen := UnitPlanner.ArrayPass.pick g.coeff g.rows g.live g.edges

def answer (D : Bank n r N F) (e : Pick (Fin g.size) ℕ) : Answer n r N F :=
  (unpack D (g.path e),Tiny.combine (g.coeff e.src e.row) (g.coeff e.dst e.row)
    (g.vector e.src) (g.vector e.dst))

def solve (D : Bank n r N F) (l : ℕ) : Row n r N F × ℕ :=
  let z := g.chosen
  ((z.1.map (g.answer D)).toArray,z.2 + 2000*(1+g.size+Bands.weight g.col) +
    5000*((1+l)*z.1.length))

variable (f : Ticket n r N → Records.Pair n r N F)
variable (s Z t j H) in
theorem picked :
    g.chosen.1 = ((g.display f).traversal s Z t j H).run.1.picks ∧
    g.chosen.2 ≤ 20000*(1+g.size+g.size+g.edges.length+Bands.weight g.col) := by
  let a := g.display f
  let d := fun e => Records.Plan.decode s Z t j H (Records.Plan.extract (a.path e))
  rw [chosen,UnitPlanner.ArrayPass.pick_eq,g.rows_eq f]
  obtain ⟨eq,b⟩ := UnitPlanner.pick_eq g.size a.supports g.live g.edges d
  refine ⟨eq,b.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [Fintype.card_fin]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => List.length_filter_le _ _) _

variable (s Z t j H) in
include f s Z t j H in
theorem short : g.chosen.1.length ≤ g.size := by
  let a := g.display f
  rw [(g.picked j s Z t H f).1]
  let v := a.traversal s Z t j H
  have eq := ((a.planned s Z t j H).recovered a.supports).2.1
  have len : v.run.1.picks.length = v.shape.length := by
    simpa only [Shell.TreeBasis.edges,List.length_map] using congrArg List.length eq
  have b := (Planner.sparse_work a.supports a.live a.edges).2.2.2.2.trans
    (Fintype.card_subtype_le _)
  rw [Fintype.card_fin] at b
  refine len.le.trans ?_
  have shape : v.shape.length =
      (Planner.sparse a.coeff a.rows a.live a.edges).result.state.rows.length := List.length_map _
  exact shape.le.trans b

variable (s Z t j H) in
include f s Z t j H in
theorem price (D : Bank n r N F) (l : ℕ) :
    (g.solve D l).2 ≤
      50000*(1+g.size+g.edges.length+Bands.weight g.col) + 5000*((1+l)*g.size) := by
  dsimp only [solve]
  apply Nat.add_le_add
  · have b := (g.picked j s Z t H f).2
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (g.short j s Z t H f))

end Graph
end UMP.UnitWall
