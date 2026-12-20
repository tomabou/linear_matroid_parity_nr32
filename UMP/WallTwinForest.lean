import UMP.WallTwinInvariant

/-!
# From a sparse graph to the input of the next transfer

This constructs the directed forest from a list of undirected edges and
a live bit for each column. It needs no ordering certificate. The bound
counts stack and root steps. It does not count RAM instructions.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis UMP.Connect
variable {C : Type} [DecidableEq C] {l : List (C × C)} {on : C → Bool}
namespace Walk

theorem bucket_bound (l : List (C × C)) (U : Finset C) :
    ∑ y ∈ U, (bucket l y).length ≤ l.length := by
  induction l with
  | nil => simp [bucket]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    have same (i : C) (ne : i ≠ y) : bucket ((x,y)::l) i = bucket l i := by
      simp [bucket,ne]
    by_cases hit : y ∈ U
    · rw [← Finset.add_sum_erase U _ hit] at ih ⊢
      have s : ∑ i ∈ U.erase y, (bucket ((x,y)::l) i).length =
          ∑ i ∈ U.erase y, (bucket l i).length :=
        Finset.sum_congr rfl (fun i m => congrArg List.length (same i (Finset.mem_erase.mp m).1))
      rw [s,show bucket ((x,y)::l) y = x :: bucket l y by simp [bucket]]
      simp only [List.length_cons]
      omega
    · have s : ∑ i ∈ U, (bucket ((x,y)::l) i).length =
          ∑ i ∈ U, (bucket l i).length :=
        Finset.sum_congr rfl (fun i m => congrArg List.length (same i (fun e => hit (e ▸ m))))
      rw [s,List.length_cons]
      omega

def start (V : List C) : State C := ⟨V.toFinset,[],V,[]⟩

theorem initial {V : List C} (all : ∀ x, x ∈ V) : Good l on (start V) := by
  refine ⟨fun x _ _ => all x,?_,?_,List.nodup_nil,?_,?_,?_⟩
  · intro x y m
    contradiction
  · intro x y _ n
    exact (n (List.mem_toFinset.mpr (all y))).elim
  · intro x y m
    contradiction
  · intro x n
    exact (n (List.mem_toFinset.mpr (all x))).elim
  · intro c _
    constructor
    · intro x y n
      exact (n (List.mem_toFinset.mpr (all x))).elim
    · intro x y z w m
      contradiction

theorem fuel (V : List C) :
    budget (neighbors l) on (start V) ≤ V.length + 2*l.length := by
  simp only [budget,start,List.length_nil,zero_add]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ V.toFinset, (neighbors l i).length := by
      apply Finset.sum_le_sum
      intro i _
      cases h : on i <;> simp [links,h]
    _ ≤ _ := by
      simpa only [neighbors,List.length_append,List.length_map,two_mul] using
        bucket_bound (l ++ l.map Prod.swap) V.toFinset

end Walk
open Walk

def forest (V : List C) (on : C → Bool) (l : List (C × C)) : List (C × C) :=
  (Walk.run (neighbors l) on (V.length + 2*l.length) (Walk.start V)).out

theorem forest_spec {X F R : Type} [Field F] {a : C → X → F} {M : R → C → F}
    {E : C → C → Prop} {V : List C} (all : ∀ x, x ∈ V)
    (live : ∀ x, on x = true ↔ Live M x)
    (align : ∀ x, Beta.Live a x ↔ Live M x)
    (p : Preserves a (tree l) E) (symm : ∀ x y, E x y → E y x) :
    let es := forest V on l
    Covers E M es ∧ (es.map Prod.fst).Nodup ∧ (∀ x y, (x,y) ∈ es → tree l x y) := by
  let s := Walk.run (neighbors l) on (V.length + 2*l.length) (Walk.start V)
  have h : Good l on s := (initial all).run_ok _
  obtain ⟨pop,finish⟩ : s.todo = [] ∧ s.roots = [] :=
    done (neighbors l) on (fuel V)
  have visited (x) (lx : Live M x) : x ∉ s.unseen := by
    intro mx
    have m := h.fresh x mx ((live _).mpr lx)
    rw [finish] at m
    contradiction
  have sub (x y) (m : (x,y) ∈ s.out) := (h.emit x y m).2.2
  refine ⟨⟨fun x y m => p.sub x y (sub _ _ m),?_,?_⟩,h.unique,sub⟩
  · intro x y e lx ly
    let R' := Relation.EqvGen (active (fun i j => (i,j) ∈ s.out) M)
    have fixed : Fixed on s.out (R' x) := by
      intro i j m li lj
      have edge : R' i j := .rel _ _ ⟨m,(live _).mp li,(live _).mp lj⟩
      exact propext ⟨fun hi => .trans _ _ _ hi edge,
        fun hj => .trans _ _ _ hj (.symm _ _ edge)⟩
    have localEq : Beta.Keeps (tree l) a (R' x) := by
      intro i j m hi hj
      have a' := (align _).mp hi
      have b' := (align _).mp hj
      exact (h.color _ fixed).1 i j (visited i a') (visited j b') m
        ((live _).mpr a') ((live _).mpr b')
    exact (p.connected _ localEq x y e ((align _).mpr lx) ((align _).mpr ly)).mp (.refl _)
  · intro x y e dx ly
    have flag : Beta.Flag E a x :=
      ⟨y,e.elim id (symm y x),(align _).mpr ly⟩
    obtain ⟨z,edge,lz⟩ := p.marked x (mt (align _).mp dx) flag
    have vz := (align _).mp lz
    have seen : x ∉ s.unseen := by
      intro mx
      have m := h.border x z mx (visited z vz) edge ((live _).mpr vz)
      rw [pop] at m
      contradiction
    obtain ⟨w,m,lw⟩ := h.leaf x seen (Bool.eq_false_iff.mpr (mt (live _).mp dx))
    exact ⟨w,m,(live _).mp lw⟩

end UMP.Shell.TreeTransfer.Twins
