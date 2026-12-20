import UMP.WallTwinWitness

/-!
# Using a pre-existing oriented thinning

A traversal that already emits distinct children with live parents can
supply the next transfer directly, without a second graph traversal.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis UMP.Connect
variable {C R X F : Type} [Field F] {M : R → C → F} {a : C → X → F}
    {l : List (C × C)} {E : C → C → Prop}

theorem swap_iff {x y : C} : (x,y) ∈ l.map Prod.swap ↔ (y,x) ∈ l := by
  constructor
  · intro m
    obtain ⟨⟨u,v⟩,h,k⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact h
  · exact fun m => List.mem_map.mpr ⟨(y,x),m,rfl⟩

theorem covers_swap (align : ∀ i, Beta.Live a i ↔ Live M i)
    (p : Preserves a (tree l) E) (symm : ∀ i j, E i j → E j i)
    (nd : (l.map Prod.snd).Nodup) (source : ∀ e ∈ l, Beta.Live a e.1) :
    Covers E M (l.map Prod.swap) ∧ ((l.map Prod.swap).map Prod.fst).Nodup := by
  refine ⟨⟨fun x y e => p.sub _ _ (.inr (swap_iff.mp e)),?_,?_⟩,?_⟩
  · intro x y e lx ly
    let path := Relation.EqvGen (active (fun i j => (i,j) ∈ l.map Prod.swap) M)
    have kept : Beta.Keeps (tree l) a (path x) := by
      intro i j m hi hj
      have li := (align _).mp hi
      have lj := (align _).mp hj
      have edge : path i j := by
        rcases m with m|m
        · exact .symm _ _ (.rel _ _ ⟨swap_iff.mpr m,lj,li⟩)
        · exact .rel _ _ ⟨swap_iff.mpr m,li,lj⟩
      exact propext ⟨fun z => .trans _ _ _ z edge,
        fun z => .trans _ _ _ z (.symm _ _ edge)⟩
    exact (p.connected _ kept x y e ((align _).mpr lx) ((align _).mpr ly)).mp (.refl _)
  · intro x y e dx ly
    have dead := mt (align x).mp dx
    obtain ⟨z,h,lz⟩ := p.marked x dead ⟨y,e.elim id (symm _ _),(align _).mpr ly⟩
    exact ⟨z,swap_iff.mpr (h.resolve_left fun m => dead (source _ m)),(align _).mp lz⟩
  · rw [List.map_map]
    exact nd

end UMP.Shell.TreeTransfer.Twins
