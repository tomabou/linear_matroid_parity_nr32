import UMP.WallTwinProject

/-!
# Sparse transfer with duplicate rows

Perform the sparse tests on representatives, replay one witnessed edge per
extra row when needed, and only then publish the owner edges. The counts
bound candidates and records, not machine instructions.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis Beta HubCut UMP.Restore
variable {P Q C X Y W F : Type} [Field F]
  {M : P → C → F} {g : Groups P Q} {E : C → C → Prop}

theorem lift_id {i j : P} :
    Lift E M id i j ↔ ∃ x y, E x y ∧ minor (M i) (M j) x y ≠ 0 := by
  constructor
  · rintro ⟨r,s,x,y,h,k,e,nz⟩
    change r = i at h
    change s = j at k
    subst i j
    exact ⟨x,y,e,nz⟩
  · rintro ⟨x,y,e,nz⟩
    exact ⟨i,j,x,y,rfl,rfl,e,nz⟩

theorem lift_key (same : ∀ u, M (g.rep (g.key u)) = M u) :
    (fun i j => Lift E (M ∘ g.rep) id (g.key i) (g.key j)) = Lift E M id := by
  funext i j
  apply propext
  simp only [lift_id,Function.comp_apply,same]

theorem lift_symm (i j : P) (h : Lift E M id i j) : Lift E M id j i := by
  obtain ⟨x,y,e,nz⟩ := lift_id.mp h
  exact lift_id.mpr ⟨x,y,e,by rw [minor_swap]; exact neg_ne_zero.mpr nz⟩

theorem lift_irrefl (i : P) : ¬ Lift E M id i i := by
  intro h
  obtain ⟨x,y,_,nz⟩ := lift_id.mp h
  exact nz (sub_eq_zero.mpr (mul_comm _ _))

theorem rep_graph {b : Q → Y → F} {L : Q → C → F} {o : Output C (ActiveRows b id) Q}
    (small : Preserves b (tree ([] ++ o.project)) (Plus (tree []) E L id)) :
    Preserves b (tree (pairs o.traces)) (Lift E L id) := by
  have eq : pairs o.traces = o.project := o.trace_ids
  have h : Plus (tree []) E L id = Lift E L id := by
    funext i j
    simp [Plus,tree]
  rw [eq]
  rwa [List.nil_append,h] at small

theorem trace_bound {b : Q → Y → F} (o : Output C (ActiveRows b id) Q)
    (D : C → List (ActiveRows b id)) (es : List (C × C)) :
    o.traces.length ≤ candidates D es o + o.inactive.length := by
  rw [Output.traces,List.length_append,List.length_map]
  exact Nat.add_le_add (by unfold candidates; omega) (List.length_filterMap_le _ _)

variable [DecidableEq Q] [DecidableEq F] [DecidableEq C]
  {b : Q → Y → F} {a : W → X → F} {owner : P → W}
  {active : Q → Bool} {D : C → List (ActiveRows b id)} {S : Q → List C}
  {es : List (C × C)} {rows : List Q} {extra : List P}

/-- Keep the candidate count and the expanded physical records of this call. -/
def run (g : Groups P Q) (active : Q → Bool) (extra : List P)
    (M : P → C → F) (b : Q → Y → F) (D : C → List (ActiveRows b id))
    (es : List (C × C)) (S : Q → List C) (rows : List Q) : ℕ × List (Edge C P) :=
  let L := M ∘ g.rep
  let o := transfer (restrict L id b) D es L S rows
  (candidates D es o,expand g active extra o.traces)

theorem run_spec [DecidableEq W]
    (same : ∀ u, M (g.rep (g.key u)) = M u)
    (cov : ∀ u, u ≠ g.rep (g.key u) → u ∈ extra)
    (live : ∀ q, active q = true ↔ Live b q)
    (align : ∀ u, Live a (owner u) ↔ Live b (g.key u))
    (d : Supports (restrict (M ∘ g.rep) id b) D)
    (cover : Covers E (restrict (M ∘ g.rep) id b) es) (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ (M ∘ g.rep) i v ≠ 0)
    (dead : ∀ q, ¬Live b q → q ∈ rows)
    {V : List C} (all : ∀ v, v ∈ V) (direct : List (W × W)) :
    let o := run g active extra M b D es S rows
    Preserves (a ∘ owner) (tree (pairs o.2)) (Lift E M id) ∧
    Preserves a (tree (direct ++ published owner o.2)) (Plus (tree direct) E M owner) ∧
    (∀ e ∈ o.2, Valid M es e) ∧
    o.1 ≤ 3 * es.length + 5 * nnz V D + 6 * nnz rows S ∧
    o.2.length ≤ o.1 + rows.length + extra.length := by
  let L := M ∘ g.rep
  let z := transfer (restrict L id b) D es L S rows
  obtain ⟨p,ha,hi,count⟩ := transfer_preserves d cover forest nd support rows dead all []
  have full := expand_preserves (g := g) (b := a ∘ owner) cov live align
    (rep_graph (o := z) p) lift_symm lift_irrefl
  rw [lift_key same] at full
  have valid := z.traces_valid (M := L) (G := E) ha (fun i n w m => (hi i n w m).2)
  refine ⟨full,owner_preserves full direct,expand_valid g same valid active extra,count,?_⟩
  have bound := trace_bound z D es
  have size : z.inactive.length = rows.length := by simp [z,transfer]
  rw [size] at bound
  exact (expand_length g active extra z.traces).trans (Nat.add_le_add bound le_rfl)

end UMP.Shell.TreeTransfer.Twins
