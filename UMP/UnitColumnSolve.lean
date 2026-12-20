import UMP.UnitColumnGraph

/-! # The packed forest returns the same row within the original fee -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall Shell.TreeBasis HI.PhaseLink.Reduced.Static
variable {N : ℕ} {g : Graph n r N F} {a : Vector (Column F) g.size}
    {D : Bank n r N F} {l : ℕ}


def solve (D : Bank n r N F) (l : ℕ) (g : Graph n r N F) (h : ℕ)
    (a : Vector (Column F) g.size) :=
  let z := selected A g h a
  let ws := z.1.map (answer A D l g h a)
  ((ws.map Prod.fst).toArray,z.2+(ws.map Prod.snd).sum)

theorem solve_eq (p : Ready h g.col a) (b : Bounded D l g) :
    (solve A D l g h a).1 = (g.solve D l).1 ∧
    (solve A D l g h a).2 + 1000*(1+g.size+Bands.weight g.col) ≤ (g.solve D l).2 := by
  obtain ⟨eq,c⟩ := selected_eq A p
  simp only [solve,Graph.solve,eq,List.map_map,Function.comp_def]
  constructor
  · apply congrArg List.toArray
    exact List.map_congr_left fun e m => (answer_eq A p b e m).1
  rw [Nat.add_right_comm]
  apply Nat.add_le_add
  · omega
  rw [← Nat.mul_assoc]
  generalize he : g.chosen.1 = es
  have bound (e) (m : e ∈ es) := (answer_eq A p b e (he.symm ▸ m)).2
  clear he
  induction es with
  | nil => simp
  | cons x l ih =>
    have z := ih fun e m => bound e (List.mem_cons_of_mem _ m)
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add z (bound x List.mem_cons_self)

end UMP.UnitCost.Columns
