import UMP.WallPlanRun

/-!
# An executable replacement for the compact traversal existence lemma

The only graph input is a list of unordered edges. A support list at each
vertex suffices even if the row type does not have a finite enumeration.
`planIndexed` builds adjacency buckets once. `plan` is the equivalent
reference implementation using a filter for each lookup. Both return an
ordinary traversal, with the original row type and decoder.
-/
namespace UMP.Shell.TreeBasis.Planner
open UMP.Shell.HubCut

variable {W X F : Type} [Field F] [DecidableEq F] [DecidableEq W] [Fintype W]
    {a : W → X → F} {D : W → List X} {t : W → Bool} {es : List (W × W)}

def select (a : W → X → F) (D : W → List X) (t : W → Bool) (es : List (W × W)) :=
  let ps := arcs D es
  passes (outgoing ps) ps (seeds a D t ps)

def indexed [Hashable W] (a : W → X → F) (D : W → List X) (t : W → Bool)
    (es : List (W × W)) :=
  let ps := arcs D es
  let m := buckets ps
  passes (fun i => m.getD i []) ps (seeds a D t ps)

theorem indexed_eq [Hashable W] [LawfulHashable W] (a : W → X → F) (D : W → List X)
    (t : W → Bool) (es : List (W × W)) : indexed a D t es = select a D t es := by
  dsimp only [indexed,select]
  rw [funext (buckets_spec (arcs D es))]

theorem select_spec (d : Supports (fun x i => a i x) D) :
    Finished (tree es) a t (arcs D es) (select a D t es) :=
  passes_spec (fun _ => rfl) (fun _ _ h => Or.symm h) (covers d) (valid d)
    (seeds_spec d (valid d))

/-- One basis, with the actual row witness of each selected direction.
No need to erase the row IDs and recover them again to use this theorem. -/
theorem select_basis (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) :
    let l := (select a D t es).state.rows
    (∀ p ∈ l, tree es p.src p.dst) ∧ LinearIndependent F (out a t l).get ∧
      Submodule.span F (Set.range (out a t l).get) = space (tree es) a (axis F t) := by
  have h := select_spec (es := es) (t := t) d
  have actual := h.visits.actual
  refine ⟨actual,h.visits.build.independent,?_⟩
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate,Submodule.mem_dualAnnihilator]
  change Submodule.span F _ ≤ LinearMap.ker f ↔ _
  rw [Submodule.span_le,Relay.get_span]
  constructor
  · intro hf
    exact h.complete (fun _ _ he => Or.symm he) (covers d) (fun i => f (axis F t i))
      (fun i hi => by simp [axis,hi])
      (fun p hp => (eval_ray f p).mp (hf (List.mem_map_of_mem hp)))
  · rintro h w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (eval_ray f p).mpr (h _ _ (actual p hp) p.row)

theorem indexed_work [Hashable W] [LawfulHashable W]
    (d : Supports (fun x i => a i x) D) (t : W → Bool) (es : List (W × W)) :
    let r := indexed a D t es
    r.pinnedPops + r.freePops = (arcs D es).length ∧
    r.pinnedPops + r.freePops ≤ 2 * es.length ∧
    r.state.rows.length ≤ Fintype.card {i // t i = true} := by
  rw [indexed_eq]
  have h := select_spec (es := es) (t := t) d
  exact ⟨h.count,h.count.le.trans (arcs_length D es),width h.visits.build.independent⟩

end UMP.Shell.TreeBasis.Planner

namespace UMP.HI.Face.Stair.Layout.Traversal
open Shell Shell.TreeBasis Shell.HubCut

variable {W X F : Type} [Field F] [DecidableEq F] [DecidableEq W] [Fintype W] {n : ℕ}
    {a : W → X → F} {D : W → List X}

def plan (a : W → X → F) (D : W → List X) (t : W → Bool) (es : List (W × W))
    (decode : Pick W X → Selection n) : Traversal W X F n :=
  let s := (Planner.select a D t es).state
  ⟨a,D,t,s.es,TreeBasis.edges s.rows,decode⟩

theorem plan_spec (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) (decode : Pick W X → Selection n) :
    (plan a D t es decode).Planned (tree es) := by
  have h := Planner.select_spec (es := es) (t := t) d
  exact ⟨X,a,_,_,⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩,
    h.visits.build,rfl,h.visits.actual,h.complete (fun _ _ he => Or.symm he) (Planner.covers d)⟩

def planIndexed [Hashable W] (a : W → X → F) (D : W → List X) (t : W → Bool)
    (es : List (W × W)) (decode : Pick W X → Selection n) : Traversal W X F n :=
  let s := (Planner.indexed a D t es).state
  ⟨a,D,t,s.es,TreeBasis.edges s.rows,decode⟩

theorem planIndexed_spec [Hashable W] [LawfulHashable W]
    (d : Supports (fun x i => a i x) D) (t : W → Bool)
    (es : List (W × W)) (decode : Pick W X → Selection n) :
    (planIndexed a D t es decode).Planned (tree es) := by
  rw [planIndexed,Planner.indexed_eq]
  exact plan_spec d t es decode

end UMP.HI.Face.Stair.Layout.Traversal
