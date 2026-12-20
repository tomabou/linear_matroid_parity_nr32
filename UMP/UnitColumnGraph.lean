import UMP.UnitColumnPick
import UMP.UnitForestRow

/-! # The same stored coefficients feed pruning, the forest and recovery -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall Shell.TreeBasis HI.PhaseLink.Reduced.Static
variable {N : ℕ} {g : Graph n r N F} {a : Vector (Column F) g.size}
    {D : Bank n r N F} {l : ℕ}


def selected (g : Graph n r N F) (h : ℕ) (a : Vector (Column F) g.size) :=
  let d := rows A h a
  let z := choose A d.1.get h a g.live g.edges
  (z.1,d.2+z.2)

theorem row_spec (p : Ready h g.col a) :
    (rows A h a).1.get = g.rows ∧
    (rows A h a).2 ≤ 40*(1+g.size+Bands.weight g.col) := by
  rw [Graph.rows,Join.offsets_eq]
  exact rows_eq A p

theorem prune_spec (p : Ready h g.col a) :
    let d := rows A h a
    (UnitPlanner.ArrayPass.sparseEdges id d.1.get g.edges).1 = g.prune.edges := by
  simp only [(row_spec A p).1]; rfl

theorem selected_eq (p : Ready h g.col a) :
    (selected A g h a).1 = g.chosen.1 ∧
    (selected A g h a).2 ≤ 40*(1+g.size+Bands.weight g.col)+g.chosen.2 := by
  obtain ⟨e,b⟩ := row_spec A p
  obtain ⟨eq,c⟩ := choose_eq A g.rows p g.live g.edges
  simp only [selected,e]
  exact ⟨eq,Nat.add_le_add b c⟩

/-- The front and rear pointer chains have at most l and 2l+1 slots,
up to the initial entry. The support written by decoding has at most
l labels. The traversal is paid even when a slot contributes nothing. -/
def Bounded (D : Bank n r N F) (l : ℕ) (g : Graph n r N F) : Prop :=
  ∀ e ∈ g.chosen.1, (g.path e).length ≤ 3*l+2 ∧ (unpack D (g.path e)).length ≤ l

def answer (D : Bank n r N F) (l : ℕ) (g : Graph n r N F)
    (h : ℕ) (a : Vector (Column F) g.size) (e : Pick (Fin g.size) ℕ) :=
  let x := coeff A h a e.src e.row
  let y := coeff A h a e.dst e.row
  let w := g.path e
  let z := unpack D w
  let out := Tiny.combine x.1 y.1 (g.vector e.src) (g.vector e.dst)
  ((z,out),x.2+y.2+500*(1+l)+400*w.length+30*z.length)

theorem answer_eq (p : Ready h g.col a) (b : Bounded D l g)
    (e : Pick (Fin g.size) ℕ) (m : e ∈ g.chosen.1) :
    (answer A D l g h a e).1 = g.answer D e ∧
      (answer A D l g h a e).2 ≤ 5000*(1+l) := by
  obtain ⟨i,j⟩ := b e m
  obtain ⟨x,y⟩ := coeff_eq A p e.src e.row
  obtain ⟨w,z⟩ := coeff_eq A p e.dst e.row
  simp only [answer,x,w]
  exact ⟨rfl,by omega⟩

end UMP.UnitCost.Columns
