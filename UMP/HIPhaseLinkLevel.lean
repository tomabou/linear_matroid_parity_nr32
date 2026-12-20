import UMP.HIPhaseLinkShell
import UMP.HIGradeOrder
import UMP.HIColumnPivotFree

/-! # The choice of released rows does not enter cumulative grade decisions -/

namespace UMP.HI.PhaseLink
open Dictionary Config Cover Layers Finset Frozen Augment Peel Reverse Bulk
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a : ℕ}
    {s u v : UMP.Selection n} {D W : Finset (Fin r)} {l : List (UMP.Selection n)}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}


def grade (s v : UMP.Selection n) (t : State (Node n r N) F) (j : ℕ) :=
  let c := setup s (liveRoots t) N
  (c.frozen t j).positivePart.grade c.base (band t s v)

def filtered (s v : UMP.Selection n) (t : State (Node n r N) F) (j : ℕ) :=
  let c := setup s (liveRoots t) N
  (c.frozen t j).positivePart.byGrade c.base (band t s v) t.A

def balanced (s v : UMP.Selection n) (t : State (Node n r N) F) (j : ℕ) : Bool :=
  let c := setup s (liveRoots t) N
  let P := (c.frozen t j).positivePart
  let e := Chart.excess c.base (band t s v)
  decide (∀ H ∈ P.cuts, e H = 1 ∨ e H = -1)

theorem outside
    (hs : Independent A s) (bound : 2*n ≤ N) (sub : D ⊆ Blocks.active A s)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    ∀ H ∈ (c.frozen t j).positivePart.cuts,
      ∀ z ∈ D.image (unitRow n N), z ∉ H := by
  intro c H hh z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have active := sub hi
  have st := (hit_frozen_input hs bound hit).2.2.2.1
  exact st.outside H (mem_filter.mp hh).1 _ (by simp [unitRow,setup,active])

theorem Frame.graded (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N) (sub : D ⊆ Blocks.active A s)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let R := required t s v ∪ D.image (unitRow n N)
    let C := incoming t s v
    Free (filtered s v t j) R C ↔ Completed A v (Blocks.active A s \ D) := by
  let c := setup s (Blocks.active A s) N
  let P := (c.frozen t j).positivePart
  obtain ⟨rows,cols⟩ := split_band f.vertex f.rows f.cols
  have eq := f.adm.det_byGrade (hit_full hs bound hit).2.2.2.1 f.cover f.roots
    f.length (outer_data hs bound hit).core.bi
  have filt : filtered s v t j = P.byGrade c.base L.vertices t.A := by
    rw [f.vertex,Chart.byGrade_union c.base t.A (outside hs bound sub hit),
      filtered,hit_roots hs bound hit]
  dsimp only
  rw [filt,← rows,← cols,free_minor,eq,f.test]

theorem Frame.oriented (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N) (sub : D ⊆ Blocks.active A s)
    (hit : (execute A s N k).1 = .hit t j x y)
    (ok : Completed A v (Blocks.active A s \ D)) :
    balanced s v t j = true := by
  have nz := f.test.mpr ok
  rw [L.det_sum] at nz
  obtain ⟨σ,_,term⟩ := exists_ne_zero_of_sum_ne_zero nz
  simp only [balanced,decide_eq_true_eq,hit_roots hs bound hit]
  intro H hh
  obtain ⟨_,_,_,_,read⟩ := f.profile hs bound hit H hh
  obtain ⟨⟨e,⟨me,cr⟩,_⟩,q⟩ := read _ (L.matches_vertices σ)
    fun _ m => L.term_nonzero term m
  have eq : Chart.excess (setup s (Blocks.active A s) N).base (band t s v) H =
      Chart.excess (setup s (Blocks.active A s) N).base L.vertices H := by
    rw [f.vertex]
    apply sum_subset subset_union_left
    intro z m no
    have out := outside hs bound sub hit H hh z ((mem_union.mp m).resolve_left no)
    simp [Frozen.hit,out]
  rw [eq,(q e me cr).2.2]
  split <;> simp

theorem triangular (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (ok : balanced s v t j = true) :
    ∀ a b, t.A a b ≠ 0 → grade s v t j b ≤ grade s v t j a := by
  let c := setup s (Blocks.active A s) N
  let P := (c.frozen t j).positivePart
  simp only [balanced,decide_eq_true_eq,hit_roots hs bound hit] at ok
  have h : P.Oriented c.base (band t s v) := ⟨fun _ m => (mem_filter.mp m).2,ok⟩
  rw [grade,hit_roots hs bound hit]
  exact h.order (hit_full hs bound hit).2.2.2.1 (outer_data hs bound hit).core.bi

end UMP.HI.PhaseLink
