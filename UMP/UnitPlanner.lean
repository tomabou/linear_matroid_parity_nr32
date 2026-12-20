import UMP.UnitPlannerStack

/-!
# The ordered seed tests and sparse recovery, with scalar charges

A directory of outgoing arcs and the state bits are initialized afresh
for each pass. For the first pass at a transfer the caller supplies
the size of its physical address range. For a packet the vertices have
consecutive indices. The sparse row lists and coefficient directory
are supplied once. A seed or a recovery request reads at most four
coefficients per candidate, from the sparse lists in TreeTransfer.pool.
-/
namespace UMP.UnitPlanner
open Shell Shell.TreeBasis Shell.TreeBasis.Planner Shell.HubCut
variable {W X F : Type} [DecidableEq W] {D : W → List X} {es : List (W × W)}
    {ps : List (Pick W X)} {s : State W X} {z : Pick W X}

def Store.link (r : Store W X) (p : Pick W X) (x : X) : Store W X :=
  ⟨(p.src,p.dst)::r.es,⟨p.src,p.dst,x⟩::p::r.rows,
    Function.update (Function.update r.fixed p.dst true) p.src true,r.free⟩

theorem link_eq (x : X) : (project s).link z x = project (seed s z x) := by
  simp only [Store.link,project,seed,bit]; rfl

variable [Field F] [DecidableEq F] {a : W → X → F} {t : W → Bool}

def plant (a : W → X → F) (D : W → List X) (t : W → Bool) :
    List (Pick W X) → Store W X × ℕ
  | [] => (⟨[],[],fun i => !t i,fun _ => false⟩,0)
  | p::l =>
    let r := plant a D t l
    if r.1.fixed p.src = false ∧ r.1.fixed p.dst = false then
      let k := some (p.dst,p.row)
      let v := match Sparse.ask a D p.src k with
        | none => r.1
        | some x => r.1.link p x
      (v,r.2+(Sparse.candidates D p.src k).length)
    else r

theorem plant_eq [Fintype W] (ps : List (Pick W X)) :
    plant a D t ps = Prod.map project id (charged a D t ps) := by
  induction ps with
  | nil => simp [plant,charged,seeds,project]
  | cons p ps ih =>
    rw [plant,charged,ih]
    simp only [Prod.map_fst,Prod.map_snd,id_eq]
    have test (s : State W X) (x : W) : (project s).fixed x = false ↔ x ∉ s.q := by simp [project]
    simp only [test]
    split
    · cases Sparse.ask a D p.src (some (p.dst,p.row)) with
      | none => rfl
      | some w => simp only [link_eq,Prod.map_apply,id_eq]
    · rfl

/-- `slots` includes vertex flags and bucket heads. Vertex and row
keys are scalar tuples. Each occurrence in the row list is visited
only through the candidate searches or the separately paid warm-up.
The counters include failed root and destination tests. -/
def pick (slots : ℕ) (a : W → X → F) (D : W → List X) (t : W → Bool) (es : List (W × W)) :=
  let r := sparseEdges D es
  let f := r.1.es
  let u := plant a D t (forward D f)
  let z := both (arcs D f) u.1
  let shape := edges z.1.rows
  let q := Sparse.recover a D shape
  let fee := 500 * (1+slots+es.length+f.length+r.2+z.2+shape.length) + 3000 * (u.2+q.2)
  (q.1.getD [],fee)

open HI.Face.Stair.Layout
variable [Hashable W] [LawfulHashable W] [Fintype W] {n : ℕ}

theorem pick_eq (slots : ℕ) (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) (decode : Pick W X → Selection n) :
    let z := pick slots a D t es
    let q := Traversal.planSparse a D t es decode
    z.1 = q.run.1.picks ∧
    z.2 ≤ 20000 * (1+slots+Fintype.card W+es.length+∑ i, (D i).length) := by
  have plan := Traversal.planSparse_spec d t es decode
  let q := Traversal.planSparse a D t es decode
  let l := sparse a D t es
  have cost := (plan.recovered d).2.2.2
  have spec : pick slots a D t es =
      (q.run.1.picks,500*(1+slots+es.length+l.retained.length+l.firstPops+
        (l.result.pinnedPops+l.result.freePops)+q.shape.length)+3000*(l.candidates+q.run.2)) := by
    unfold pick
    simp only [sparseEdges_eq,plant_eq,Prod.map_fst,Prod.map_snd,id_eq,both_eq]
    rfl
  obtain ⟨kept,first,second,seed,rows⟩ := sparse_work d t es
  have le : Fintype.card {i // t i = true} ≤ Fintype.card W := Fintype.card_subtype_le _
  have len : q.shape.length = l.result.state.rows.length := List.length_map _
  change q.run.2 ≤ q.shape.length + 4 * ∑ i, (D i).length at cost
  dsimp only
  rw [spec]
  refine ⟨rfl,?_⟩
  dsimp only [l] at *
  omega

end UMP.UnitPlanner
