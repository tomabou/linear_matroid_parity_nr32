import UMP.UnitIndexAnswers

/-! # The entire numerical forest with concrete path work space -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

open Shell.TreeBasis HI.PhaseLink.Reduced.Static HI.PhaseLink.Reduced.Static.Stream
variable {g : Graph n r N F} {c : Vector (Columns.Column F) g.size}

def forest (D : Bank n r N F) (l : ℕ) (g : Graph n r N F) (h : ℕ)
    (c : Vector (Columns.Column F) g.size) (b : Buffers ℕ) :=
  let z := Columns.selected A g h c
  let w := answers A D l g h c z.1 b
  ((w.1.1.toArray,w.1.2),z.2+w.2)

/-- Both coefficients and the child-level maxima are obtained from the
same concrete execution. The next forest can use the returned buffers. -/
theorem forest_spec (ok : Columns.Ready h g.col c) (legal : Allowed a D g)
    (paths : Columns.Bounded D l g) (room : Space a l b) :
    let z := forest A D l g h c b
    z.1.1 = (g.solve D l).1 ∧ Space a l z.1.2 ∧
      z.2 + 1000*(1+g.size+Bands.weight g.col) ≤ (g.solve D l).2 := by
  obtain ⟨eq,_⟩ := Columns.selected_eq A ok
  have sub : (Columns.selected A g h c).1 ⊆ g.chosen.1 := fun _ m => eq ▸ m
  obtain ⟨out,sz,cost⟩ := run_answers A legal paths room _ sub (c:=c) (h:=h)
  obtain ⟨same,fee⟩ := Columns.solve_eq A ok paths
  dsimp only [forest]
  rw [out]
  exact ⟨same,sz,(Nat.add_le_add_right (Nat.add_le_add_left cost _) _).trans fee⟩

end Traces

end UMP.UnitCost.DirectIndex
