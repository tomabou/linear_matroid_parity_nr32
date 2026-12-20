import UMP.UnitGraphs

/-!
# Remembering the first supplier of an unoriented edge

The two vertex numbers are stored in increasing order in a scratch
directory. The payload keeps the original orientation and the original
two positions, so retrieval reproduces the exact physical path.
-/
namespace UMP.UnitWall
open Shell.TreeBasis HI.PhaseLink.Reduced.Static
variable {I P Q : Type} {v : ℕ}

def plain (a b : Fin v) := (min a b,max a b)

theorem plain_eq (a b c d : Fin v) :
    plain a b = plain c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [plain,Prod.mk.injEq,min_def,max_def]
  split_ifs <;> omega

@[macro_inline] def lookupEdge (owner : I → Fin v) (xy : List (I × I)) :=
  let edge := fun z : I × I => plain (owner z.1) (owner z.2)
  let q := indexed edge xy
  fun e : Pick (Fin v) ℕ => q (plain e.src e.dst)

@[macro_inline] def pathFor (rows : List I) (xy : List (I × I)) (owner : I → Fin v)
    (restore : I → I → I → List P) :=
  let back := lookupEdge owner xy
  let a := rows.toArray
  fun e : Pick (Fin v) ℕ =>
    match a[e.row]?,back e with
    | some u,some (x,y) => restore u x y
    | _,_ => []

variable {n r N : ℕ} {F : Type} {prev : Cache n r N F} {es : List (Visible.End n r N F)}

theorem edge_eq (owner : I → Visible.Vertex prev es) (xy : List (I × I))
    (e : Pick (Visible.Vertex prev es) ℕ) :
    lookupEdge owner xy e = xy.find? (Visible.oriented prev es owner e) := by
  apply indexed_semantic
  intro u _
  simp only [Visible.oriented,decide_eq_true_iff]
  exact plain_eq _ _ _ _

theorem path_eq (rows : List I) (xy : List (I × I)) (owner : I → Visible.Vertex prev es)
    (read : P → Records.Pair n r N F) (restore : I → I → I → List P)
    (e : Pick (Visible.Vertex prev es) ℕ) :
    (pathFor rows xy owner restore e).map read =
      Visible.highPath prev es rows xy owner (fun a b c => (restore a b c).map read) e := by
  simp only [pathFor,edge_eq (prev := prev) (es := es),Visible.highPath,List.getElem?_toArray]
  cases rows[e.row]? <;> cases xy.find? (Visible.oriented prev es owner e) <;> rfl

end UMP.UnitWall
