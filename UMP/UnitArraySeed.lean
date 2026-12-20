import UMP.UnitArrayForest

/-! # Planting seeds with two indexed pins -/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X F : Type} {v : ℕ} (addr : W → Fin v)


variable [Field F] [DecidableEq F]

def plant (a : Fin v → X → F) (D : Fin v → List X) (t : Fin v → Bool) :
    List (Pick (Fin v) X) → Frame (Fin v) X v × ℕ
  | [] => (⟨[],[],Vector.ofFn (fun i => !t i),Vector.ofFn (fun _ => false)⟩,0)
  | p::l =>
    let r := plant a D t l
    if !r.1.fixed.get p.src && !r.1.fixed.get p.dst then
      let k := some (p.dst,p.row)
      let w := match Sparse.ask a D p.src k with
        | none => r.1
        | some x => link id r.1 p x
      (w,r.2+(Sparse.candidates D p.src k).length)
    else r

theorem plant_eq (a : Fin v → X → F) (D : Fin v → List X) (t : Fin v → Bool)
    (ps : List (Pick (Fin v) X)) :
    Prod.map (view id) id (plant a D t ps) = UnitPlanner.plant a D t ps := by
  induction ps with
  | nil =>
    simp only [plant,UnitPlanner.plant,Prod.map_apply,view,get_fn,Function.comp_id,id_eq]
  | cons p l ih =>
    rw [plant,UnitPlanner.plant,← ih]
    simp only [Prod.map_fst,Prod.map_snd,id_eq,Bool.and_eq_true,Bool.not_eq_true']
    let r := (plant a D t l).1
    have e : (view id r).fixed = r.fixed.get := rfl
    rw [e]
    split
    · cases Sparse.ask a D p.src (some (p.dst,p.row)) with
      | none => rfl
      | some x =>
        simp only [Prod.map_apply,id_eq,link_eq id Function.injective_id]
    rfl

end UMP.UnitPlanner.ArrayPass
