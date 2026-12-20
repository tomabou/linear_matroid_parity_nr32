import UMP.WallTwinBridge

/-!
# One whole transition between panels with duplicate columns and rows

The input retained graph is on the previous physical records. Publication
of that graph supplies the columns of the next transfer. Output records
are expanded back to physical rows before the next owner projection.
-/
namespace UMP.Shell.TreeTransfer.Twins
open Beta TreeBasis HubCut UMP.Restore

variable {C U T P Q X Y W F : Type} [Field F] {M : P → C → F}
    {owner : P → W} {a : W → X → F} {b : Q → Y → F} {g : Groups P Q}
    {G : U → U → Prop} {l : List (Edge T U)} {slot : U → C}
    {active : Q → Bool} {D : C → List (ActiveRows b id)} {S : Q → List C}
    {V : List C} {rows : List Q} {extra : List P}
    {Upp : U → T → F} {upperEdges : List (T × T)}

def occupied {R : Type} (D : C → List R) (x : C) := !(D x).isEmpty

theorem occupied_iff {R : Type} {D : C → List R} {L : R → C → F}
    (d : Supports L D) (x : C) : occupied D x = true ↔ UMP.Connect.Live L x := by
  simp only [occupied,UMP.Connect.Live,← d.hit]
  cases D x with
  | nil => simp
  | cons y l => exact ⟨fun _ => ⟨y,List.mem_cons_self⟩,fun _ => rfl⟩

variable [DecidableEq C]

theorem size_of_nodup {E : List (C × C)} (all : ∀ x, x ∈ V)
    (nd : (E.map Prod.fst).Nodup) : E.length ≤ V.length := by
  have sub : (E.map Prod.fst).toFinset ⊆ V.toFinset := fun i _ => List.mem_toFinset.mpr (all i)
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le V)
  rwa [List.toFinset_card_of_nodup nd,List.length_map] at h

variable [DecidableEq Q] [DecidableEq F]

/-- Supplying the upper records, rather than an already oriented forest. -/
def advance (slot : U → C) (l : List (Edge T U)) (V : List C)
    (g : Groups P Q) (active : Q → Bool) (extra : List P)
    (M : P → C → F) (b : Q → Y → F) (D : C → List (ActiveRows b id))
    (S : Q → List C) (rows : List Q) :=
  let es := forest V (occupied D) (published slot l)
  run g active extra M b D es S rows

theorem advance_spec [DecidableEq W]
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
    let es := forest V (occupied D) (published slot l)
    let o := advance slot l V g active extra M b D S rows
    Preserves (a ∘ owner) (tree (pairs o.2)) (Lift G (unpack slot M) id) ∧
    Preserves a (tree (direct ++ published owner o.2))
      (Plus (tree direct) G (unpack slot M) owner) ∧
    (∀ e ∈ o.2, Valid M es e ∧
      ∃ z ∈ oriented l, restore slot l (e.x,e.y) = some z ∧ Valid Upp upperEdges z ∧
        minor (unpack slot M e.i) (unpack slot M e.j) z.i z.j ≠ 0) ∧
    o.1 ≤ 3 * V.length + 5 * nnz V D + 6 * nnz rows S ∧
    o.2.length ≤ o.1 + rows.length + extra.length := by
  obtain ⟨cover,unique,sub⟩ :=
    forest_spec all (occupied_iff d) (live_coeff same align) (published_preserves prev)
      (push_symm slot symm)
  obtain ⟨physical,publish,good,count,size⟩ :=
    run_spec same cov live align d cover unique nd support dead all direct
  rw [lift_push] at physical
  have eq : Plus (tree direct) (Push slot G) M owner =
      Plus (tree direct) G (unpack slot M) owner := by
    unfold Plus
    rw [lift_push]
  rw [eq] at publish
  refine ⟨physical,publish,?_,count.trans ?_,size⟩
  · intro e m
    obtain ⟨mem,nz⟩ := good e m
    exact ⟨⟨mem,nz⟩,linked valid (sub _ _ mem) nz⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (size_of_nodup all unique))
      le_rfl) le_rfl

end UMP.Shell.TreeTransfer.Twins
