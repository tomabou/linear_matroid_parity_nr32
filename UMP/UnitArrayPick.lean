import UMP.UnitArraySeed

/-! # The concrete forest procedure has the same candidates, pops and total price -/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X F : Type} {v : ℕ} (addr : W → Fin v)


variable [Field F] [DecidableEq F]

def pick (a : Fin v → X → F) (D : Fin v → List X) (t : Fin v → Bool)
    (es : List (Fin v × Fin v)) :=
  let r := sparseEdges id D es
  let f := r.1
  let u := plant a D t (forward D f)
  let z := both id (arcs D f) u.1
  let shape := edges z.1.rows
  let q := Sparse.recover a D shape
  let fee := 500*(1+v+es.length+f.length+r.2+z.2+shape.length)+3000*(u.2+q.2)
  (q.1.getD [],fee)

theorem pick_eq (a : Fin v → X → F) (D : Fin v → List X) (t : Fin v → Bool)
    (es : List (Fin v × Fin v)) :
    pick a D t es = UnitPlanner.pick v a D t es := by
  unfold pick UnitPlanner.pick
  simp only [sparse_eq id Function.injective_id,← plant_eq,Prod.map_fst,Prod.map_snd,id_eq,
    ← both_eq id Function.injective_id]
  rfl

end UMP.UnitPlanner.ArrayPass
