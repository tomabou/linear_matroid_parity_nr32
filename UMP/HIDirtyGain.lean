import UMP.HIDirtyInside

/-! # Certify the gain without scalar rank tests on the two outer arms -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

open Finset Peel

omit [Fintype V] in
theorem minor_of_support {ι : Type} [Fintype ι] [DecidableEq ι]
    (bi : Bipartite c.base A) (L : Frozen.Selection V ι)
    (cols : ∀ i, c.base (L.col i) = false)
    (empty : rest (pattern A) L.vertices L.vertices = ∅) :
    (L.minor A).det ≠ 0 := by
  apply (free_minor L).mp
  apply free_rest.mp
  let R := univ.image L.row
  let C := univ.image L.col
  obtain ⟨sub,closed,_⟩ := rest_spec A R C
  have side z (hz : z ∈ C) : c.base z = false := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact cols i
  have le : rest A R C ⊆ rest (pattern A) L.vertices L.vertices := by
    apply (rest_spec (pattern A) L.vertices L.vertices).2.2
    · exact sub.trans subset_union_right
    intro z hz u mu e
    have nz := (bi.col (side _ (sub hz))).mp (pattern_iff.mp e).symm
    have base := (bi _ _ nz).1
    have ru : u ∈ R := (mem_union.mp mu).resolve_right fun h =>
      Bool.noConfusion (base.symm.trans (side u h))
    obtain ⟨w,hw,ne,edge⟩ := closed _ hz u ru nz
    exact ⟨w,hw,ne,pattern_iff.mpr (.inl edge)⟩
  rw [empty] at le
  intro f e z m
  exact (notMem_empty _ (le m)).elim

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

def fringe (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :=
  Config.interior t.A (footprint t x y) (portals t x y)

theorem fringe_completed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (ok : fringe t x y) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) := by
  obtain ⟨ι,fi,de,L,mem,_,cols,test⟩ := hit_minor hs bound hit
  have a := outer_data hs bound hit
  have incl : portals t x y ⊆ footprint t x y := fun _ m =>
    (mem_footprint _).mpr (.inl (List.mem_append.mpr (a.path m)))
  apply test.mp
  apply minor_of_support a.core.bi L cols
  rw [mem]
  exact a.reduce incl ok

theorem fringe_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (ok : fringe t x y) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (fringe_completed hs bound hit ok).independent))

end UMP.HI.Reverse
