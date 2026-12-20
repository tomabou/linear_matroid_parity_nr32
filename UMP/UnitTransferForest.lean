import UMP.UnitArrayForest

/-!
# The number of retained edges is charged by physical stack pops

A successful pop contributes at most one new edge. This proof does not
require the input to be a graph on distinct vertices.
-/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X : Type} {v : ℕ} (addr : W → Fin v) (a : Table W X v)

theorem drain_length (b : Bool) (k : ℕ) (r : Frame W X v) (s : Work (Pick W X)) :
    let z := drain addr a b k r s
    z.1.es.length ≤ r.es.length + z.2 := by
  induction k generalizing r s with
  | zero => exact le_rfl
  | succ k ih =>
    cases s with
    | nil => exact le_rfl
    | cons e st =>
      obtain ⟨p,l⟩ := e
      simp only [drain]
      split
      · have := ih r (push l st)
        omega
      · have h := ih (step addr r b p) (push (a.get (addr p.dst)) (push l st))
        have e : (step addr r b p).es.length = r.es.length+1 := by cases b <;> rfl
        omega

theorem complete_length (k : ℕ) (l : List (Pick W X)) (r : Frame W X v) :
    let z := complete addr a k l r
    z.1.es.length ≤ r.es.length + z.2 := by
  induction l generalizing r with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [complete]
    split
    · exact ih r
    · have h := drain_length addr a false k (beginAt addr r p.src)
        (push (a.get (addr p.src)) [])
      specialize ih (drain addr a false k (beginAt addr r p.src)
        (push (a.get (addr p.src)) [])).1
      have e : (beginAt addr r p.src).es.length = r.es.length := rfl
      dsimp only
      omega

theorem retained (D : W → List X) (es : List (W × W)) :
    let z := sparseEdges addr D es
    z.1.length ≤ z.2 := by
  let ps := arcs D es
  let z := zero W X v
  let t := index addr ps
  let l := ps.filter fun p => z.fixed.get (addr p.src)
  have e := drain_length addr t true ps.length z (push l [])
  have f := complete_length addr t ps.length ps (drain addr t true ps.length z (push l [])).1
  have q : z.es.length = 0 := rfl
  change (complete addr t ps.length ps (drain addr t true ps.length z (push l [])).1).1.es.length ≤
    (drain addr t true ps.length z (push l [])).2+
      (complete addr t ps.length ps (drain addr t true ps.length z (push l [])).1).2
  omega

end UMP.UnitPlanner.ArrayPass
