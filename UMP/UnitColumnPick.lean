import UMP.UnitColumnSeed
import UMP.UnitColumnRecover

/-! # The paid probes fit in the forest allowance even on failure -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open Shell.TreeBasis
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}
    (D : Fin v → List ℕ) {i : Fin v} {k : Option (Fin v × ℕ)}

open Shell.TreeBasis.Planner UnitPlanner.ArrayPass

/-- Each sweep builds the adjacency array, initializes the flags, scans
its starting list and uses a bounded number of operations per stack pop.
Form both lists of arcs before traversing them. -/
def scans (v e f a b x y : ℕ) :=
  60+70*v+50*(e+f)+70*(a+b)+80*(x+y)

def choose (h : ℕ) (a : Vector (Column F) v) (t : Fin v → Bool)
    (es : List (Fin v × Fin v)) :=
  let r := sparseEdges id D es
  let f := r.1
  let u := seed A D h a t (forward D f)
  let z := both id (arcs D f) u.1
  let shape := edges z.1.rows
  let q := replay A D h a shape
  let pay := scans v es.length f.length (arcs D es).length (arcs D f).length r.2 z.2
  (q.1.getD [],pay+u.2+q.2+20*(1+shape.length))

theorem choose_eq (p : Ready h col a) (t : Fin v → Bool) (es : List (Fin v × Fin v)) :
    (choose A D h a t es).1 = (pick (valAt col) D t es).1 ∧
      (choose A D h a t es).2 ≤ (pick (valAt col) D t es).2 := by
  let r := sparseEdges id D es
  let f := r.1
  let l := forward D f
  let u := plant (valAt col) D t l
  let z := both id (arcs D f) u.1
  let shape := edges z.1.rows
  have le : l.length ≤ f.length := List.length_filterMap_le _ _
  have x := arcs_length D es
  have y := arcs_length D f
  obtain ⟨eq,price⟩ := seed_eq A D p t l
  obtain ⟨ans,cost⟩ := replay_eq A D p shape
  dsimp only [choose,pick]
  rw [eq]
  constructor
  · exact congrArg (fun m => Option.getD m []) ans
  change scans v es.length f.length (arcs D es).length (arcs D f).length r.2 z.2 +
      (seed A D h a t l).2+(replay A D h a shape).2+20*(1+shape.length) ≤
      500*(1+v+es.length+f.length+r.2+z.2+shape.length) +
        3000*(u.2+(Sparse.recover (valAt col) D shape).2)
  change (seed A D h a t l).2 ≤ 7+10*v+60*l.length+180*u.2 at price
  unfold scans
  omega

end UMP.UnitCost.Columns
