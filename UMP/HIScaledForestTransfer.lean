import UMP.HIScaledForestRecover

/-!
# From the sparse transfer to the space of signed forest directions

Use the actual emitted rows for active components and one actual answer
for each inactive query with a hit. Projection to owners is performed only
after minor testing. The output keeps its original row IDs and columns.
-/

namespace UMP.Shell.TreeBasis
open Beta
variable {W X V F : Type} [Field F] {a : W → X → F}
    {H G K : W → W → Prop}

/-- Sufficient for `forest_span`, and stable under further thinning. -/
structure Preserves (a : W → X → F) (H G : W → W → Prop) : Prop where
  sub : ∀ i j, H i j → G i j
  connected : ∀ b, Keeps H a b → Keeps G a b
  marked : ∀ i, ¬Live a i → Flag G a i → Flag H a i

theorem Preserves.trans (p : Preserves a H G) (q : Preserves a G K) :
    Preserves a H K :=
  ⟨fun i j h => q.sub i j (p.sub i j h),
    fun b h => q.connected b (p.connected b h),
    fun i dead h => p.marked i dead (q.marked i dead h)⟩

theorem Preserves.span [AddCommGroup V] [Module F V] (p : Preserves a H G)
    (hs : ∀ i j, H i j → H j i) (gs : ∀ i j, G i j → G j i) (v : W → V) :
    space H a v = space G a v :=
  forest_span gs hs p.sub p.connected p.marked v

end UMP.Shell.TreeBasis

namespace UMP.Shell.TreeTransfer
open TreeBasis Beta HubCut

variable {W X C R F : Type} [Field F] {a : W → X → F} {owner : R → W}
    {G : C → C → Prop} {M : R → C → F}
    {es : List (C × C)} {S : R → List C}

abbrev ActiveRows (a : W → X → F) (owner : R → W) := {r // Beta.Live a (owner r)}

/-- Reading the endpoint pair of a successful inactive-row test. -/
def answerPair (owner : R → W) (a : W → X → F)
    (p : R × ℕ × Option (Answer C (ActiveRows a owner))) : Option (W × W) :=
  p.2.2.map fun z => (owner p.1,owner z.row.val)

def Output.project (o : Output C (ActiveRows a owner) R) : List (W × W) :=
  o.active.map (fun e => (owner e.i.val,owner e.j.val)) ++
    o.inactive.filterMap (answerPair owner a)

theorem Output.project_iff (o : Output C (ActiveRows a owner) R) (i j : W) :
    (i,j) ∈ o.project ↔
    (∃ e ∈ o.active, owner e.i.val = i ∧ owner e.j.val = j) ∨
    (∃ r n z, (r,n,some z) ∈ o.inactive ∧ owner r = i ∧ owner z.row.val = j) := by
  rw [project,List.mem_append,List.mem_map,List.mem_filterMap]
  simp only [Prod.mk.injEq]
  apply or_congr_right
  constructor
  · rintro ⟨⟨r,n,_|z⟩,mem,e⟩
    · contradiction
    · exact ⟨r,n,z,mem,Prod.mk.inj (Option.some.inj e)⟩
  · rintro ⟨r,n,z,mem,rfl,rfl⟩
    exact ⟨(r,n,some z),mem,rfl⟩

/-- Physical IDs and the successor pair stay attached until projection.
No quotient by owner equality is used in taking the minors. -/
def Output.traces (o : Output C (ActiveRows a owner) R) : List (Edge C R) :=
  o.active.map (fun e => ⟨e.x,e.y,e.i.val,e.j.val⟩) ++
    o.inactive.filterMap (fun p => p.2.2.map (fun z => ⟨z.x,z.y,p.1,z.row.val⟩))

theorem Output.trace_ids (o : Output C (ActiveRows a owner) R) :
    o.traces.map (fun e => (owner e.i,owner e.j)) = o.project := by
  rw [traces,List.map_append,List.map_map,List.map_filterMap,project]
  simp only [Option.map_map]
  rfl

theorem Output.traces_valid (o : Output C (ActiveRows a owner) R)
    (ha : ∀ e ∈ o.active, Valid (restrict M owner a) es e)
    (hi : ∀ r n z, (r,n,some z) ∈ o.inactive →
      (z.x,z.y) ∈ es ∧ Correct G (restrict M owner a) (M r) z) :
    ∀ e ∈ o.traces, Valid M es e := by
  intro e mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    exact ha r m
  · obtain ⟨⟨r,n,_|z⟩,m,eq⟩ := List.mem_filterMap.mp h
    · contradiction
    · simp only [Option.map_some,Option.some.injEq] at eq
      subst e
      have valid := hi _ _ _ m
      exact ⟨valid.1,valid.2.2⟩

variable [DecidableEq F] [DecidableEq C] {D : C → List (ActiveRows a owner)}

/-- The charge and the graph summary refer to one and the same transfer.
Rows whose owner is dead are included in the query list. Extra queries
do not invalidate the result. -/
theorem transfer_preserves (d : Supports (restrict M owner a) D)
    (cover : Covers G (restrict M owner a) es) (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ M i v ≠ 0)
    (rows : List R) (dead : ∀ r, ¬Beta.Live a (owner r) → r ∈ rows)
    {V : List C} (all : ∀ v, v ∈ V) (direct : List (W × W)) :
    let o := transfer (restrict M owner a) D es M S rows
    Preserves a (tree (direct ++ o.project)) (Plus (tree direct) G M owner) ∧
      (∀ e ∈ o.active, Valid (restrict M owner a) es e) ∧
      (∀ r n z, (r,n,some z) ∈ o.inactive →
        r ∈ rows ∧ (z.x,z.y) ∈ es ∧ Correct G (restrict M owner a) (M r) z) ∧
      candidates D es o ≤ 3 * es.length + 5 * nnz V D + 6 * nnz rows S := by
  intro o
  obtain ⟨active,_,found,correct,count⟩ :=
    transfer_spec d cover forest nd support rows (fun r => owner r.val) all
  have sub (i j) (h : (i,j) ∈ direct ++ o.project) : Plus (tree direct) G M owner i j := by
    rcases List.mem_append.mp h with h | h
    · exact .inl (.inl h)
    rcases (o.project_iff i j).mp h with ⟨e,m,rfl,rfl⟩ | ⟨r,n,z,m,rfl,rfl⟩
    · obtain ⟨he,nz⟩ := active e m
      exact .inr ⟨e.i.val,e.j.val,e.x,e.y,rfl,rfl,cover.genuine _ _ he,nz⟩
    · obtain ⟨he,nz⟩ := (correct r n z m).2.2
      exact .inr ⟨r,z.row.val,z.x,z.y,rfl,rfl,he,nz⟩
  have before (i j) (h : tree direct i j) : tree (direct ++ o.project) i j :=
    h.imp (List.mem_append_left _) (List.mem_append_left _)
  refine ⟨⟨?_,?_,?_⟩,active,correct,count⟩
  · rintro i j (h|h)
    · exact sub i j h
    · exact plus_symm (G := tree direct) (fun _ _ e => Or.symm e) _ _ (sub j i h)
  · intro color kept
    apply (plus_keeps _).mpr
    refine ⟨fun i j edge => kept i j (before _ _ edge),?_⟩
    apply (quiet_iff d cover).mp
    intro e mem
    apply kept _ _ _ e.i.property e.j.property
    exact .inl (List.mem_append_right _ ((o.project_iff _ _).mpr (.inl ⟨e,mem,rfl,rfl⟩)))
  · intro i inactive flagged
    rcases plus_flag.mp flagged with ⟨j,e,live⟩ | ⟨r,rfl,hit⟩
    · exact ⟨j,before i j e,live⟩
    obtain ⟨n,z,m⟩ := (found r).mpr ⟨dead r inactive,hit⟩
    exact ⟨owner z.row.val,.inl (List.mem_append_right _
      ((o.project_iff _ _).mpr (.inr ⟨r,n,z,m,rfl,rfl⟩))),z.row.property⟩

end UMP.Shell.TreeTransfer
