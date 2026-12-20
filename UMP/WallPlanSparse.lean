import UMP.WallPlanCharge

/-!
# Sparse forest planning with concrete row witnesses and charges

The proof constructs both traversals, all roots and the ordered list
of row identifiers. The first pass runs on the input graph. The second
is confined to a directed forest with at most one incoming edge per
vertex. Its seed tests include all failed searches. The charges count
stack pops and candidate rows, not RAM instructions.
-/
namespace UMP.Shell.TreeBasis.Planner
open Beta HubCut

variable {W X F : Type} [Field F] {a : W → X → F} {D : W → List X}
    {t : W → Bool} {es : List (W × W)} [DecidableEq W]

structure Output (W X : Type) where
  retained : List (W × W)
  firstPops : ℕ
  candidates : ℕ
  result : Run W X

structure Certified (a : W → X → F) (D : W → List X) (t : W → Bool)
    (es : List (W × W)) (o : Output W X) : Prop where
  kept : Preserves a (tree o.retained) (tree es)
  distinct : (o.retained.map Prod.snd).Nodup
  done : Finished (tree o.retained) a t (arcs D o.retained) o.result
  first : o.firstPops ≤ 2 * es.length
  seedCost : o.candidates ≤ 2 * (∑ i ∈ (o.retained.map Prod.snd).toFinset, (D i).length)
    + o.retained.length

variable {o : Output W X}

theorem Certified.actual (h : Certified a D t es o) :
    ∀ p ∈ o.result.state.rows, tree es p.src p.dst :=
  fun _ hp => h.kept.sub _ _ (h.done.visits.actual _ hp)

theorem Certified.complete (h : Certified a D t es o)
    (d : Supports (fun x i => a i x) D) (z : W → F) (zero : ∀ i, t i = false → z i = 0)
    (rows : ∀ p ∈ o.result.state.rows, a p.src p.row * z p.dst = a p.dst p.row * z p.src) :
    Vanishes (tree es) a z := by
  have van := h.done.complete (fun _ _ he => Or.symm he) (covers d) z zero rows
  obtain ⟨dead,bal⟩ := (summarize (fun _ _ he => Or.symm he)).mp van
  exact (summarize (fun _ _ he => Or.symm he)).mpr
    ⟨fun i hi hf => dead _ hi (h.kept.marked _ hi hf),
      fun i j hi hj same => bal i j hi hj (fun b hb => same b (h.kept.connected b hb))⟩

variable [Fintype W] [DecidableEq F] [Hashable W]

/-- Both graph traversals use concrete adjacency buckets. The first
does not read a field value. The only two-row searches in the planner
are the charged tests on distinct children of the retained forest. -/
def sparse (a : W → X → F) (D : W → List X) (t : W → Bool)
    (es : List (W × W)) : Output W X :=
  let z := thin D es
  let f := z.state.es
  let r := charged a D t (forward D f)
  ⟨f,z.pinnedPops + z.freePops,r.2,indexedPass (arcs D f) r.1⟩

variable [LawfulHashable W]

theorem sparse_spec (d : Supports (fun x i => a i x) D) (t : W → Bool) (es : List (W × W)) :
    Certified a D t es (sparse a D t es) := by
  obtain ⟨kept,fresh,live,pops⟩ := thin_spec d es
  obtain ⟨b,cost⟩ := charged_spec d live fresh t
  exact ⟨kept,fresh,passes_spec (buckets_spec _) (fun _ _ h => Or.symm h)
    (covers d) (valid d) b,pops,cost⟩

theorem sparse_work (d : Supports (fun x i => a i x) D) (t : W → Bool) (es : List (W × W)) :
    let r := sparse a D t es
    r.retained.length ≤ Fintype.card W ∧ r.firstPops ≤ 2 * es.length ∧
    r.result.pinnedPops + r.result.freePops ≤ 2 * r.retained.length ∧
    r.candidates ≤ 2 * (∑ i, (D i).length) + r.retained.length ∧
    r.result.state.rows.length ≤ Fintype.card {i // t i = true} := by
  have h := sparse_spec d t es
  exact ⟨by simpa using h.distinct.length_le_card,h.first,
    h.done.count.le.trans (arcs_length _ _),
    h.seedCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))) _),
    width h.done.visits.build.independent⟩

/-- The executable selector already returns independent witnesses on the
original rows. This applies even if visibility drops whole components. -/
theorem sparse_basis (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) :
    let l := (sparse a D t es).result.state.rows
    (∀ p ∈ l, tree es p.src p.dst) ∧ LinearIndependent F (out a t l).get ∧
      Submodule.span F (Set.range (out a t l).get) = space (tree es) a (axis F t) := by
  have h := sparse_spec d t es
  refine ⟨h.actual,h.done.visits.build.independent,?_⟩
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate,Submodule.mem_dualAnnihilator]
  change Submodule.span F _ ≤ LinearMap.ker f ↔ _
  rw [Submodule.span_le,Relay.get_span]
  constructor
  · intro hf
    exact h.complete d (fun i => f (axis F t i)) (fun i hi => by simp [axis,hi])
      (fun p hp => (eval_ray f p).mp (hf (List.mem_map_of_mem hp)))
  · rintro hf w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (eval_ray f p).mpr (hf _ _ (h.actual p hp) p.row)

end UMP.Shell.TreeBasis.Planner

namespace UMP.HI.Face.Stair.Layout.Traversal
open Shell Shell.TreeBasis Shell.HubCut

variable {W X F : Type} [Field F] [DecidableEq F] [DecidableEq W] [Fintype W]
    [Hashable W] {n : ℕ} {a : W → X → F} {D : W → List X}

def planSparse (a : W → X → F) (D : W → List X) (t : W → Bool) (es : List (W × W))
    (decode : Pick W X → Selection n) : Traversal W X F n :=
  let s := (Planner.sparse a D t es).result.state
  ⟨a,D,t,s.es,TreeBasis.edges s.rows,decode⟩

theorem planSparse_spec [LawfulHashable W] (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) (decode : Pick W X → Selection n) :
    (planSparse a D t es decode).Planned (tree es) := by
  have h := Planner.sparse_spec d t es
  exact ⟨X,a,_,_,⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩,
    h.done.visits.build,rfl,h.actual,h.complete d⟩

end UMP.HI.Face.Stair.Layout.Traversal
