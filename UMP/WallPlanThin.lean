import UMP.WallPlan

/-!
# One orientation per child before any minor tests

Use the same stack with no invisible vertices and no seeds. A column
constant on all row indices is used only in the proof of the first pass.
This makes all tests tautological while preserving exactly the live set.
It gives a directed forest with distinct children, with the full colour
and dead-neighbour properties, even for loops and repeated input edges.
-/
namespace UMP.Shell.TreeBasis.Planner
open Beta HubCut UMP.Restore

variable {W X F : Type} [Field F] {a : W → X → F} {D : W → List X}
    {es : List (W × W)} {ps : List (Pick W X)} {G : W → W → Prop}

/-- Proof-only coefficients. -/
def mark (F : Type) [Field F] (D : W → List X) (i : W) (_ : X) : F :=
  if (D i).isEmpty then 0 else 1

theorem mark_live (d : Supports (fun x i => a i x) D) (i : W) :
    Live (mark F D) i ↔ Live a i := by
  constructor
  · rintro ⟨x,hx⟩
    cases he : D i with
    | nil => simp [mark,he] at hx
    | cons y ys => exact ⟨y,(d.hit i y).mp (by simp [he])⟩
  · rintro ⟨x,hx⟩
    have hm := (d.hit i x).mpr hx
    cases he : D i with
    | nil => simp [he] at hm
    | cons y ys => exact ⟨x,by simp [mark,he]⟩

structure Shape (D : W → List X) (es : List (W × W)) (ps : List (Pick W X))
    (q : W → Prop) : Prop where
  clear : ∀ i, ¬q i
  exactEdges : edges ps = es
  nodup : (es.map Prod.snd).Nodup
  source : ∀ e ∈ es, D e.1 ≠ []

theorem mark_shape {q : W → Prop} (h : Build (mark F D) (fun _ => true) es ps q) :
    Shape D es ps q := by
  induction h with
  | start => exact ⟨by simp,rfl,by simp,by simp⟩
  | pass _ _ hj _ => contradiction
  | @branch es l q i j x _ _ fresh _ hx _ ih =>
    refine ⟨?_,?_,?_,?_⟩
    · rintro k (h|⟨_,h⟩)
      · exact ih.clear k h
      · exact ih.clear i h
    · exact congrArg (List.cons (i,j)) ih.exactEdges
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih.nodup⟩
      rw [← ih.exactEdges]
      intro mem
      obtain ⟨e,he,heq⟩ := List.mem_map.mp mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact (fresh _ hp).2 heq
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|h
      · intro h
        change D i = [] at h
        simp [mark,h] at hx
      · exact ih.source _ h
  | seed _ _ _ _ _ _ _ det _ => exact (det (by simp [minor,mark])).elim

def start (W X : Type) : State W X := ⟨[],[],∅,∅⟩

theorem mark_fixed : Fixed G (mark F D) (fun _ => true) ps (start W X) := by
  refine ⟨?_,by simp [start],by simp [start],?_,rfl⟩
  · simpa [start] using (Build.start (a := mark F D) (t := fun _ => true))
  · intro p _ _ _ _
    simp [minor,mark]

variable [DecidableEq W]

theorem Finished.preserves {run : Run W X}
    (h : Finished G (mark F D) (fun _ => true) ps run)
    (d : Supports (fun x i => a i x) D) (sym : ∀ i j, G i j → G j i)
    (cov : Covers G a ps) :
    Preserves a (tree run.state.es) G := by
  have b := h.visits
  have sh := mark_shape b.build
  have visitSrc (p) (hp : p ∈ ps) : p.src ∈ run.state.u :=
    (Finset.mem_union.mp (h.all _ hp)).resolve_left (sh.clear _)
  constructor
  · have sub (i j : W) (e : (i,j) ∈ run.state.es) : G i j := by
      rw [← sh.exactEdges] at e
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact b.actual _ hr
    rintro i j (e|e)
    · exact sub _ _ e
    · exact sym _ _ (sub _ _ e)
  · intro c keep
    obtain ⟨c',hc',agree⟩ := b.extend c (fun i j e hi hj =>
      keep i j e ((mark_live d i).mp hi) ((mark_live d j).mp hj))
    intro i j e hi hj
    obtain ⟨x,hx⟩ := cov _ _ e hi
    obtain ⟨y,hy⟩ := cov _ _ (sym _ _ e) hj
    have mi := (mark_live d i).mpr hi
    have mj := (mark_live d j).mpr hj
    rw [← agree _ (visitSrc _ hx) mi,← agree _ (visitSrc _ hy) mj,hc' _ _ e mi mj]
  · rintro i dead ⟨j,e,hj⟩
    obtain ⟨x,hx⟩ := cov _ _ (sym _ _ e) hj
    have ui := (Finset.mem_union.mp (h.sat _ hx (h.all _ hx))).resolve_left (sh.clear _)
    obtain ⟨k,hk,live⟩ := b.flag _ ui (fun hi => dead ((mark_live d _).mp hi))
    exact ⟨k,hk,(mark_live d _).mp live⟩

variable [Hashable W]

def indexedPass (ps : List (Pick W X)) (s : State W X) :=
  let m := buckets ps
  passes (fun i => m.getD i []) ps s

def thin (D : W → List X) (es : List (W × W)) :=
  indexedPass (arcs D es) (start W X)

variable [LawfulHashable W]

theorem thin_finished (d : Supports (fun x i => a i x) D) (es : List (W × W)) :
    Finished (tree es) (mark F D) (fun _ => true) (arcs D es) (thin D es) := by
  apply passes_spec (buckets_spec _) (fun _ _ h => Or.symm h) _ _ mark_fixed
  · exact fun i j e hi => covers d i j e ((mark_live d i).mp hi)
  · intro p hp
    obtain ⟨e,nz⟩ := valid d p hp
    obtain ⟨x,hx⟩ := (mark_live d _).mpr ⟨p.row,nz⟩
    exact ⟨e,hx⟩

theorem thin_spec (d : Supports (fun x i => a i x) D) (es : List (W × W)) :
    let z := thin D es
    Preserves a (tree z.state.es) (tree es) ∧
    (z.state.es.map Prod.snd).Nodup ∧ (∀ e ∈ z.state.es, D e.1 ≠ []) ∧
    z.pinnedPops + z.freePops ≤ 2 * es.length := by
  have h := thin_finished d es
  have sh := mark_shape h.visits.build
  exact ⟨h.preserves d (fun _ _ he => Or.symm he) (covers d),
    sh.nodup,sh.source,h.count.le.trans (arcs_length _ _)⟩

end UMP.Shell.TreeBasis.Planner
