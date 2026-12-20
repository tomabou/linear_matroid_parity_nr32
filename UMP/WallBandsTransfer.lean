import UMP.WallBandsRows
import UMP.WallTwinThin

/-! # One transfer from actual sparse columns

The restricted column lists and all query row supports are constructed
from the same stored matrix. There is no incoming support or covering
forest hypothesis. The exact comparison graph here is the lift of the
input graph through that matrix. The previous graph need not be complete.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands.Columns
open Finset UMP.Shell UMP.Shell.Beta UMP.Shell.TreeTransfer
open UMP.Shell.TreeTransfer.Twins UMP.Shell.TreeBasis UMP.Shell.HubCut

variable {F : Type} [Field F] [DecidableEq F] {v q p : ℕ}
    (m : Columns v F) (a : Fin q → Bool)

def mark (F : Type) [Field F] (a : Fin q → Bool) (i : Fin q) (_ : Unit) : F :=
  if a i then 1 else 0

omit [DecidableEq F] in
theorem live (i : Fin q) : a i = true ↔ Live (mark F a) i := by
  cases h : a i <;> simp [Live,mark,h]

def activeAt (F : Type) [Field F] (a : Fin q → Bool) (i : Fin q) :
    Option (ActiveRows (mark F a) id) :=
  if h : a i then some ⟨i,(live (F := F) a i).mp h⟩ else none

omit [DecidableEq F] in
theorem active_iff (i : Fin q) (r : ActiveRows (mark F a) id) :
    activeAt F a i = some r ↔ i = r.val := by
  have enabled := (live (F := F) a r.val).mpr r.property
  by_cases eq : i = r.val
  · subst i; simp [activeAt,enabled]
  · simp [activeAt,eq,Subtype.ext_iff]

def activeLists (x : Fin v) :=
  (rows m q x).filterMap (activeAt F a)

theorem supports :
    Supports (restrict (value m q) id (mark F a)) (activeLists m a) := by
  constructor
  · intro x
    apply List.Nodup.filterMap _ (distinct m q x)
    intro i j r hi hj
    exact ((active_iff a i r).mp hi).trans ((active_iff a j r).mp hj).symm
  · intro x r
    change r ∈ activeLists m a x ↔ value m q r.val x ≠ 0
    rw [activeLists,List.mem_filterMap]
    constructor
    · rintro ⟨i,mz,e⟩
      exact ((active_iff a i r).mp e) ▸ (mem_rows m q x i).mp mz
    · exact fun nz => ⟨r.val,(mem_rows m q x _).mpr nz,(active_iff a _ r).mpr rfl⟩

theorem active_cost :
    nnz (List.finRange v) (activeLists m a) ≤ ∑ i, (m i).keys.length := by
  refine le_trans ?_ (columns_le m q)
  exact List.sum_le_sum fun i _ => List.length_filterMap_le _ _

variable (g : Groups (Fin p) (Fin q))
    (l : List (Fin v × Fin v))

def matrix (i : Fin p) := value m q (g.key i)

/-- Work of the preliminary thinning, candidate tests and actual retained
physical records. Representatives with no spare copy need no extra slot. -/
def transferStep :=
  let d := activeLists m a
  let z := Planner.thin d l
  let f := z.state.es.map Prod.swap
  let extras := (List.finRange p).filter fun i => decide (i ≠ g.rep (g.key i))
  let o := Twins.run g a extras (matrix m g) (mark F a) d f
    (transpose m q) (List.finRange q)
  (z.pinnedPops + z.freePops, o)

theorem transfer_full {E : Fin v → Fin v → Prop}
    (prev : Preserves (fun i x => restrict (value m q) id (mark F a) x i) (tree l) E)
    (sym : ∀ i j, E i j → E j i) :
    let o := transferStep m a g l
    let z := Planner.thin (activeLists m a) l
    Preserves (mark F a ∘ g.key) (tree (pairs o.2.2)) (Lift E (matrix m g) id) ∧
    (∀ e ∈ o.2.2, Valid (matrix m g) (z.state.es.map Prod.swap) e) ∧
    o.1 ≤ 2 * l.length ∧
    o.2.1 ≤ 3*v + 11 * (∑ i, (m i).keys.length) ∧
    o.2.2.length ≤ o.2.1 + q + p := by
  let u := restrict (value m q) id (mark F a)
  have align (i : Fin v) : Live (fun i x => u x i) i ↔ UMP.Connect.Live u i := Iff.rfl
  obtain ⟨cover,nd,_,pops⟩ :=
    thin_cover (supports m a) align prev sym
  have eq : matrix m g ∘ g.rep = value m q := by
    funext i
    simp only [Function.comp_apply,matrix,g.exactKey i]
  have same : ∀ i, matrix m g (g.rep (g.key i)) = matrix m g i := by
    intro i
    unfold matrix
    rw [g.exactKey]
  let xs := (List.finRange p).filter fun i => decide (i ≠ g.rep (g.key i))
  have extras (i : Fin p) (ne : i ≠ g.rep (g.key i)) : i ∈ xs :=
    List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true ne⟩
  have dead (i : Fin q) (_ : ¬ Live (mark F a) i) : i ∈ List.finRange q := List.mem_finRange _
  have full : ∀ i, Live ((mark F a) ∘ g.key) (id i) ↔ Live (mark F a) (g.key i) :=
    fun _ => Iff.rfl
  have spec := Twins.run_spec (M := matrix m g) same extras (live (F := F) a) full
    (D := activeLists m a) (by rw [eq]; exact supports m a)
    (E := E) (by rw [eq]; exact cover) nd
    (nodup_transpose m q) (by rw [eq]; exact mem_transpose m q) dead
    (fun i => List.mem_finRange i) []
  obtain ⟨kept,_,valid,count,size⟩ := spec
  have lim := size_of_nodup (fun i => List.mem_finRange i) nd
  have copies : xs.length ≤ (List.finRange p).length := List.length_filter_le _ _
  have one := active_cost m a
  have two : nnz (List.finRange q) (transpose m q) ≤ ∑ i, (m i).keys.length :=
    transpose_le m q
  simp only [List.length_finRange] at copies lim size
  refine ⟨kept,valid,pops,count.trans ?_,size.trans ?_⟩
  · omega
  · exact Nat.add_le_add_left copies _


theorem transfer_spec :
    let o := transferStep m a g l
    let z := Planner.thin (activeLists m a) l
    Preserves (mark F a ∘ g.key) (tree (pairs o.2.2)) (Lift (tree l) (matrix m g) id) ∧
    (∀ e ∈ o.2.2, Valid (matrix m g) (z.state.es.map Prod.swap) e) ∧
    o.1 ≤ 2 * l.length ∧
    o.2.1 ≤ 3*v + 11 * (∑ i, (m i).keys.length) ∧
    o.2.2.length ≤ o.2.1 + q + p := by
  let u := restrict (value m q) id (mark F a)
  have reflex : Preserves (fun i x => u x i) (tree l) (tree l) :=
    ⟨fun _ _ e => e, fun _ h => h, fun _ _ h => h⟩
  exact transfer_full m a g l reflex (fun _ _ e => Or.symm e)

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands.Columns
