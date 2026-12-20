import UMP.UnitArrayWalk

/-! # A shared direct-address table for the two forest sweeps -/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X F : Type} {v : ℕ} (addr : W → Fin v)


def both (ps : List (Pick W X)) (r : Frame W X v) : Frame W X v × ℕ :=
  let adj := index addr ps
  let fuel := ps.length
  let init := ps.filter fun p => r.fixed.get (addr p.src)
  let left := drain addr adj true fuel r (push init [])
  let right := complete addr adj fuel ps left.1
  (right.1,left.2+right.2)

def zero (W X : Type) (v : ℕ) : Frame W X v :=
  ⟨[],[],Vector.ofFn (fun _ => false),Vector.ofFn (fun _ => false)⟩

def sparseEdges (D : W → List X) (es : List (W × W)) :=
  let z := both addr (arcs D es) (zero W X v)
  (z.1.es,z.2)

theorem get_fn {α : Type} (f : Fin v → α) : (Vector.ofFn f).get = f := by
  funext i
  change (Vector.ofFn f)[i.val] = _
  simp

variable [DecidableEq W] (inj : Function.Injective addr)
include inj

theorem both_eq (ps : List (Pick W X)) (r : Frame W X v) :
    Prod.map (view addr) id (both addr ps r) = UnitPlanner.both ps (view addr r) := by
  let a := index addr ps
  let init := ps.filter (fun p => r.fixed.get (addr p.src))
  have d := drain_eq addr a inj true ps.length r (push init [])
  rw [flat_push,flat,List.append_nil] at d
  rw [UnitPlanner.both,← index_eq addr inj]
  change _ = let s := UnitPlanner.drain (a.get ∘ addr) true ps.length (view addr r) init
             let t := UnitPlanner.complete (a.get ∘ addr) ps.length ps s.1
             (t.1,s.2+t.2)
  rw [← d]
  simp only [Prod.map_fst,Prod.map_snd,id_eq,← complete_eq addr a inj]
  rfl

theorem sparse_eq (D : W → List X) (es : List (W × W)) :
    sparseEdges addr D es = Prod.map UnitPlanner.Store.es id (UnitPlanner.sparseEdges D es) := by
  have h : view addr (zero W X v) = ⟨[],[],fun _ => false,fun _ => false⟩ := by
    simp only [view,zero,get_fn]; rfl
  rw [UnitPlanner.sparseEdges,← h,← both_eq addr inj]
  rfl

end UMP.UnitPlanner.ArrayPass
