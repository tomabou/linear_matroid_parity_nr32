import UMP.ShellTreeTransferQuery

/-!
# Active and inactive output from a shared retained forest

The transfer receives sparse supports of active columns and inactive
rows. It shares one incidence table among the latter. The counts here
bound minor candidates and incidences, not RAM instructions.
-/

namespace UMP.Shell.TreeTransfer
open UMP.Restore UMP.Connect UMP.Shell.HubCut

variable {K R C B I : Type} [Field K] [DecidableEq K] [DecidableEq C]
  {M : R → C → K} {D : C → List R} {es : List (C × C)} {E : C → C → Prop}
  {U : I → C → K} {S : I → List C}

structure Output (C R I : Type) where
  active : List (Edge C R)
  inactive : List (I × ℕ × Option (Answer C R))

def transfer (M : R → C → K) (D : C → List R) (es : List (C × C))
    (U : I → C → K) (S : I → List C) (rows : List I) : Output C R I :=
  let T := prepare M D es
  ⟨(build M D es).2,rows.map fun i => (i,query M T (U i) (S i))⟩

def Output.has (o : Output C R I) (i : I) :=
  ∃ n a, (i,n,some a) ∈ o.inactive

def Output.visits (o : Output C R I) := (o.inactive.map fun r => r.2.1).sum

def nnz (L : List C) (D : C → List R) := (L.map fun v => (D v).length).sum

theorem batch_bound (d : Supports M D) (cover : Covers E M es)
    (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ U i v ≠ 0) (rows : List I) :
    (transfer M D es U S rows).visits ≤ 3 * nnz rows S := by
  unfold Output.visits transfer nnz
  induction rows with
  | nil => simp
  | cons i rows ih =>
    have h : (query M (prepare M D es) (U i) (S i)).1 ≤ 3 * (S i).length := by
      have b := (query_forest d cover forest (nd i) (support i)).1
      cases e : S i with
      | nil => simp [query]
      | cons v vs =>
        rw [e,List.length_cons] at b
        rw [List.length_cons]
        omega
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem batch_valid (d : Supports M D) (cover : Covers E M es)
    (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ U i v ≠ 0)
    (rows : List I) (i : I) (n : ℕ) (a : Answer C R)
    (m : (i,n,some a) ∈ (transfer M D es U S rows).inactive) :
    i ∈ rows ∧ (a.x,a.y) ∈ es ∧ Correct E M (U i) a := by
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp m
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  have h := (query_forest d cover forest (nd j) (support j)).2
  rw [e] at h
  exact ⟨mem,h⟩

theorem batch_iff (d : Supports M D) (cover : Covers E M es)
    (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ U i v ≠ 0)
    (rows : List I) (i : I) :
    (transfer M D es U S rows).has i ↔ i ∈ rows ∧ Bridge.Hit E M (U i) := by
  constructor
  · rintro ⟨n,a,m⟩
    obtain ⟨mem,_,he,nz⟩ := batch_valid d cover forest nd support rows i n a m
    exact ⟨mem,a.row,a.x,a.y,he,nz⟩
  · rintro ⟨m,hit⟩
    have h := (query_forest d cover forest (nd i) (support i)).2
    cases e : query M (prepare M D es) (U i) (S i) with
    | mk n o =>
      rw [e] at h
      cases o with
      | none => exact (h hit).elim
      | some a => exact ⟨n,a,List.mem_map.mpr ⟨i,m,congrArg (i,·) e⟩⟩

omit [DecidableEq K] in
theorem sum_support (D : C → List R) {V : List C} (all : ∀ v, v ∈ V) (s : Finset C) :
    (∑ v ∈ s, (D v).length) ≤ nnz V D := by
  calc
    _ ≤ ∑ v ∈ V.toFinset, (D v).length := Finset.sum_le_sum_of_subset
      (fun v _ => List.mem_toFinset.mpr (all v))
    _ ≤ nnz V D := by
      clear all
      unfold nnz
      induction V with
      | nil => simp
      | cons v vs ih =>
        rw [List.toFinset_cons,List.map_cons,List.sum_cons]
        by_cases seen : v ∈ vs.toFinset
        · rw [Finset.insert_eq_of_mem seen]
          omega
        · rw [Finset.sum_insert seen]
          omega

/-- Two passes inspect the child/parent pools, once in each of build
and prepare. Each emitted spoke uses one additional pivot test and an
inactive visit uses at most two tests. Charging one test to every emitted
edge also covers the independent pivot pair. -/
def candidates (D : C → List R) (es : List (C × C)) (o : Output C R I) :=
  2 * (es.map fun p => (pool D p.1 p.2).length).sum + o.active.length + 2 * o.visits

theorem transfer_spec (d : Supports M D) (cover : Covers E M es)
    (forest : (es.map Prod.fst).Nodup)
    (nd : ∀ i, (S i).Nodup) (support : ∀ i v, v ∈ S i ↔ U i v ≠ 0)
    (rows : List I) (label : R → B) {V : List C} (all : ∀ v, v ∈ V) :
    let o := transfer M D es U S rows
    (∀ e ∈ o.active, Valid M es e) ∧
    (∀ a b, Relation.EqvGen (emitted o.active label) a b ↔
      Relation.EqvGen (full E M label) a b) ∧
    (∀ i, o.has i ↔ i ∈ rows ∧ Bridge.Hit E M (U i)) ∧
    (∀ i n a, (i,n,some a) ∈ o.inactive → i ∈ rows ∧ (a.x,a.y) ∈ es ∧ Correct E M (U i) a) ∧
    candidates D es o ≤ 3 * es.length + 5 * nnz V D + 6 * nnz rows S := by
  refine ⟨build_valid d,components_iff d cover label,batch_iff d cover forest nd support rows,
    batch_valid d cover forest nd support rows,?_⟩
  have poolBound := pool_total D forest
  have activeBound := build_length M D es
  have inactiveBound := batch_bound d cover forest nd support rows
  have h := sum_support D all (es.map Prod.fst).toFinset
  have k := sum_support D all (build M D es).1
  change 2 * (es.map fun p => (pool D p.1 p.2).length).sum + (build M D es).2.length +
    2 * (transfer M D es U S rows).visits ≤ _
  omega

end UMP.Shell.TreeTransfer
