import UMP.UnitArrayForest
import UMP.UnitSheetPrice
import UMP.UnitTerminals

/-!
# The scalar part of a terminal packet

Every vertex carries a live bit and a two-term numerical column. The
path routine is evaluated only on selected witnesses. Before the two
forest scans all row lists are materialized once in vertex order.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Shell.TreeBasis
structure Graph (n r N : ℕ) (F : Type) where
  size : ℕ
  col : Fin size → UnitColumn F
  live : Fin size → Bool
  edges : List (Fin size × Fin size)
  vector : Fin size → Ray n r N F
  path : Pick (Fin size) ℕ → List (Ticket n r N)

namespace Graph
variable (g : Graph n r N F) (showPair : Ticket n r N → Records.Pair n r N F)

def display : Packet n r N F :=
  ⟨g.size,g.col,g.live,g.edges,fun a => (g.vector a).value,fun e => (g.path e).map showPair⟩

def coeff (i : Fin g.size) (a : ℕ) := (g.col i)[a]?.getD 0

variable [DecidableEq F]

@[macro_inline] def rows := Join.offsets fun i => (g.col i).keys.filter (fun a => decide (g.coeff i a ≠ 0))

theorem rows_eq : g.rows = (g.display showPair).rows := by
  rw [rows,Join.offsets_eq]; rfl

def prune :=
  let d := g.rows
  let u := UnitPlanner.ArrayPass.sparseEdges id d g.edges
  {g with edges := u.1}

theorem prune_eq : g.prune.display showPair = (g.display showPair).prune.2 := by
  rw [prune,rows,Join.offsets_eq,UnitPlanner.ArrayPass.sparse_eq id Function.injective_id,
    UnitPlanner.sparseEdges_eq]
  rfl

end Graph

def graph (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (v : ℕ) (vs : Fin v → Tag n r N)
    (col : Fin v → UnitColumn F) (es : List (Fin v × Fin v))
    (path : Pick (Fin v) ℕ → List (Ticket n r N)) : Graph n r N F :=
  ⟨v,col,active B p ∘ vs,es,image B D p ∘ vs,path⟩

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem graph_eq {i l : ℕ} :
    let E := Visible.bucket s Z t j (B.atlas.set p) prev l i
    let k := Visible.size prev E
    let interp := explain s Z t j (B.atlas.set p) prev B.atlas D
    ∀ (col : Fin k → UnitColumn F) (es : List (Fin k × Fin k))
      (path : Pick (Fin k) ℕ → List (Ticket n r N)),
    (graph B D p k (vertex (board B D p l i) k) col es path).display interp =
      Visible.packet s Z t j (B.atlas.set p) prev E col es (fun e => (path e).map interp) := by
  intro E k interp col es path
  have a : active B p ∘ vertex (board B D p l i) k =
      fun x => Visible.live s Z t j (B.atlas.set p) (Visible.key prev E x) := by
    funext x
    obtain ⟨mx,eq⟩ := w.vertex_eq (i := i) (l := l) x
    rw [Function.comp_apply,w.live mx,eq]
  have b : (fun x => ((image B D p ∘ vertex (board B D p l i) k) x).value) =
      fun x => Visible.value s Z t j (B.atlas.set p) prev (Visible.key prev E x) := by
    funext x
    obtain ⟨mx,eq⟩ := w.vertex_eq (i := i) (l := l) x
    rw [Function.comp_apply,w.picture mx,eq]
  dsimp only [Graph.display,graph]
  rw [a,b]; rfl

end Here
end UMP.UnitWall
