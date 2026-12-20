import UMP.WallTwinStep
import UMP.WallPlanThin

/-!
# Shared thinning and duplicate-aware transfer

The planner's first traversal can feed the transfer. No second traversal
of the graph is required. The bound counts pops, candidates and physical
records of the same call.
-/
namespace UMP.Shell.TreeTransfer.Twins
open Beta TreeBasis HubCut UMP.Restore
variable {C U T P Q X Y W F R : Type} [Field F]
    [DecidableEq C] [Hashable C] [LawfulHashable C]

theorem thin_cover {L : R → C → F} {D : C → List R} {c : C → X → F}
    {E : C → C → Prop} {l : List (C × C)} (d : Supports L D)
    (align : ∀ i, Live c i ↔ UMP.Connect.Live L i) (p : Preserves c (tree l) E)
    (symm : ∀ i j, E i j → E j i) :
    let z := Planner.thin D l
    let es := z.state.es.map Prod.swap
    Covers E L es ∧ (es.map Prod.fst).Nodup ∧
    (∀ x y, (x,y) ∈ es → tree l x y) ∧
    z.pinnedPops + z.freePops ≤ 2 * l.length := by
  let z := Planner.thin D l
  obtain ⟨thin,nd,source,pops⟩ := Planner.thin_spec (a := fun i r => L r i) d l
  have keep : Preserves c (tree z.state.es) (tree l) := by
    refine ⟨thin.sub,?_,?_⟩
    · intro color k i j h li lj
      have f : Keeps (tree z.state.es) (fun i r => L r i) color :=
        fun u v e lu lv => k u v e ((align u).mpr lu) ((align v).mpr lv)
      exact thin.connected _ f i j h ((align _).mp li) ((align _).mp lj)
    · rintro i dead ⟨j,e,lj⟩
      obtain ⟨k,h,lk⟩ := thin.marked i (mt (align _).mpr dead) ⟨j,e,(align _).mp lj⟩
      exact ⟨k,h,(align _).mpr lk⟩
  have src : ∀ e ∈ z.state.es, Live c e.1 := by
    intro e m
    apply (align _).mpr
    apply (occupied_iff d _).mp
    simpa [occupied] using source e m
  obtain ⟨cover,unique⟩ := covers_swap align (keep.trans p) symm nd src
  exact ⟨cover,unique,fun i j h => keep.sub i j (.inr (swap_iff.mp h)),pops⟩

variable {M : P → C → F}
    {owner : P → W} {a : W → X → F} {b : Q → Y → F} {g : Groups P Q}
    {G : U → U → Prop} {l : List (Edge T U)} {slot : U → C}
    {active : Q → Bool} {D : C → List (ActiveRows b id)} {S : Q → List C}
    {V : List C} {rows : List Q} {extra : List P}
    {Upp : U → T → F} {upperEdges : List (T × T)}
    [DecidableEq Q] [DecidableEq F]

def advanceThin (slot : U → C) (l : List (Edge T U))
    (g : Groups P Q) (active : Q → Bool) (extra : List P)
    (M : P → C → F) (b : Q → Y → F) (D : C → List (ActiveRows b id))
    (S : Q → List C) (rows : List Q) :=
  let z := Planner.thin D (published slot l)
  (z.pinnedPops + z.freePops, run g active extra M b D (z.state.es.map Prod.swap) S rows)

theorem advanceThin_spec [DecidableEq W]
    (prev : Preserves (coeff M owner a ∘ slot) (tree (pairs l)) G)
    (symm : ∀ i j, G i j → G j i) (valid : ∀ e ∈ l, Valid Upp upperEdges e)
    (same : ∀ u, M (g.rep (g.key u)) = M u)
    (cov : ∀ u, u ≠ g.rep (g.key u) → u ∈ extra)
    (live : ∀ q, active q = true ↔ Live b q)
    (align : ∀ u, Live a (owner u) ↔ Live b (g.key u))
    (d : Supports (restrict (M ∘ g.rep) id b) D)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ (M ∘ g.rep) i v ≠ 0)
    (dead : ∀ q, ¬Live b q → q ∈ rows)
    (all : ∀ v, v ∈ V) (direct : List (W × W)) :
    let es := (Planner.thin D (published slot l)).state.es.map Prod.swap
    let out := advanceThin slot l g active extra M b D S rows
    let o := out.2
    Preserves (a ∘ owner) (tree (pairs o.2)) (Lift G (unpack slot M) id) ∧
    Preserves a (tree (direct ++ published owner o.2))
      (Plus (tree direct) G (unpack slot M) owner) ∧
    (∀ e ∈ o.2, Valid M es e ∧
      ∃ z ∈ oriented l, restore slot l (e.x,e.y) = some z ∧ Valid Upp upperEdges z ∧
        minor (unpack slot M e.i) (unpack slot M e.j) z.i z.j ≠ 0) ∧
    out.1 ≤ 2 * l.length ∧
    o.1 ≤ 3 * V.length + 5 * nnz V D + 6 * nnz rows S ∧
    o.2.length ≤ o.1 + rows.length + extra.length := by
  obtain ⟨cover,unique,sub,pops⟩ := thin_cover d (live_coeff same align)
    (published_preserves prev) (push_symm slot symm)
  obtain ⟨physical,publish,good,count,size⟩ :=
    run_spec same cov live align d cover unique nd support dead all direct
  rw [lift_push] at physical
  have eq : Plus (tree direct) (Push slot G) M owner =
      Plus (tree direct) G (unpack slot M) owner := by
    unfold Plus
    rw [lift_push]
  rw [eq] at publish
  refine ⟨physical,publish,?_,pops.trans (Nat.mul_le_mul_left _ (published_length slot l)),
    count.trans ?_,size⟩
  · intro e m
    obtain ⟨mem,nz⟩ := good e m
    exact ⟨⟨mem,nz⟩,linked valid (sub _ _ mem) nz⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (size_of_nodup all unique))
      le_rfl) le_rfl

end UMP.Shell.TreeTransfer.Twins
