import UMP.UnitColumn
import UMP.WallPlanSparse
import UMP.WallStreamRun
import UMP.WallRecordExtract
import UMP.HIWallDisplayProbe
import UMP.WallProbeSideTable

/-! # From a finite weighted graph and prefix witnesses to a cache entry

The input names a sparse table and its witness paths. Neither a proposed
independent set of rows nor a traversal order is an input. The determinant
comparison is a specification. The output procedure does not evaluate any
determinant or iterate over linear functionals.
-/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Augment Peel Reverse
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
set_option synthInstance.maxSize 4096

structure Packet (n r N : ℕ) (F : Type) where
  size : ℕ
  col : Fin size → UnitColumn F
  live : Fin size → Bool
  edges : List (Fin size × Fin size)
  image : Fin size → (Node n r N ⊕ Node n r N) → F
  path : Pick (Fin size) ℕ → List (Records.Pair n r N F)

namespace Packet
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}

variable (g : Packet n r N F)

def coeff (i : Fin g.size) (a : ℕ) := (g.col i)[a]?.getD 0

def rows (i : Fin g.size) := (g.col i).keys.filter fun a => decide (g.coeff i a ≠ 0)

theorem supports : Supports (fun a i => g.coeff i a) g.rows := by
  refine ⟨fun i => (UnitColumn.nodup_keys (m := g.col i)).filter _,?_⟩
  intro i a
  simp only [rows,List.mem_filter,decide_eq_true_eq,UnitColumn.mem_keys]
  exact and_iff_right_of_imp fun nz => by
    by_contra ne
    exact nz (by rw [coeff,UnitColumn.getElem?_eq_none ne]; rfl)

section
variable (s Z t j H)

def traversal :=
  Traversal.planSparse g.coeff g.rows g.live g.edges
    (fun e => Records.Plan.decode s Z t j H (Records.Plan.extract (g.path e)))

def panel : Entry n r N F := (g.traversal s Z t j H).displayPanel g.image

theorem planned : (g.traversal s Z t j H).Planned (tree g.edges) :=
  Traversal.planSparse_spec g.supports _ _ _

/-- Counts of pops and inspected candidates, including the recovery pass.
Explicit zero entries in a sparse column can only increase the RHS. -/
theorem work :
    let z := Planner.sparse g.coeff g.rows g.live g.edges
    let p := g.traversal s Z t j H
    let w := ∑ i, (g.col i).keys.length
    z.firstPops + z.result.pinnedPops + z.result.freePops + z.candidates + p.run.2 ≤
      2*g.edges.length + 4*g.size + 6*w := by
  intro z p w
  obtain ⟨ret,a,b,c,d⟩ := Planner.sparse_work g.supports g.live g.edges
  have e : (∑ i, (g.rows i).length) ≤ w := sum_le_sum fun i _ => List.length_filter_le _ _
  have f := ((g.planned s Z t j H).recovered g.supports).2.2.2
  have small := d.trans (Fintype.card_subtype_le _)
  rw [Fintype.card_fin] at ret small
  have size : p.shape.length = z.result.state.rows.length := List.length_map _
  change p.run.2 ≤ p.shape.length + 4 * ∑ i, (g.rows i).length at f
  change z.retained.length ≤ g.size at ret
  change z.result.state.rows.length ≤ g.size at small
  dsimp only [z,p] at *
  omega

end
end Packet
end UMP.HI.PhaseLink.Reduced.Static
