import UMP.HIScaledForestBuild

/-!
# Executable selection of a triangular forest, seed pass

Only the first support entry at a live source is needed as a pivot.
Process both orientations of supplied edges. When neither endpoint is
pinned, query a sparse two-row minor. A successful query pins both
endpoints, a failed query certifies the exact test for a later branch.
The pass processes the tail first, matching the order of `Build`.
-/
namespace UMP.Shell.TreeBasis.Planner
open UMP.Restore UMP.Shell.Beta UMP.Shell.HubCut

variable {W X F : Type} [Field F] {a : W → X → F} {D : W → List X}
    {t : W → Bool} {G : W → W → Prop} {es : List (W × W)}
    {ps : List (Pick W X)} {p : Pick W X}

/-- Orientations with a live source and a concrete pivot. -/
def arcs (D : W → List X) (es : List (W × W)) : List (Pick W X) :=
  (es ++ es.map Prod.swap).filterMap fun ij =>
    (D ij.1).head?.map fun x => ⟨ij.1,ij.2,x⟩

theorem arcs_length (D : W → List X) (es : List (W × W)) :
    (arcs D es).length ≤ 2 * es.length := by
  simpa [arcs,two_mul] using List.length_filterMap_le
    (f := fun ij : W × W => (D ij.1).head?.map fun x => (⟨ij.1,ij.2,x⟩ : Pick W X))
    (l := es ++ es.map Prod.swap)

def Valid (G : W → W → Prop) (a : W → X → F) (ps : List (Pick W X)) : Prop :=
  ∀ p ∈ ps, G p.src p.dst ∧ a p.src p.row ≠ 0

def Covers (G : W → W → Prop) (a : W → X → F) (ps : List (Pick W X)) : Prop :=
  ∀ i j, G i j → Live a i → ∃ x, (⟨i,j,x⟩ : Pick W X) ∈ ps

theorem valid (d : Supports (fun x i => a i x) D) : Valid (tree es) a (arcs D es) := by
  intro p hp
  obtain ⟨⟨i,j⟩,hij,hm⟩ := List.mem_filterMap.mp hp
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hm
  refine ⟨?_, (d.hit i x).mp (List.mem_of_mem_head? hx)⟩
  rcases List.mem_append.mp hij with h|h
  · exact Or.inl h
  · obtain ⟨⟨k,m⟩,hk,eq⟩ := List.mem_map.mp h
    change (m,k) = (i,j) at eq
    cases eq
    exact Or.inr hk

theorem covers (d : Supports (fun x i => a i x) D) : Covers (tree es) a (arcs D es) := by
  intro i j hij hi
  obtain ⟨x,hx,_⟩ := TreeTransfer.leader (x := i) d hi
  have head : (D i).head? = some x := by simpa using hx
  refine ⟨x,List.mem_filterMap.mpr ⟨(i,j),List.mem_append.mpr ?_,?_⟩⟩
  · exact hij.imp_right (fun h => List.mem_map.mpr ⟨(j,i),h,rfl⟩)
  · simp [head]

structure State (W X : Type) where
  es : List (W × W)
  rows : List (Pick W X)
  q : Finset W
  u : Finset W

variable {s : State W X}

def Tested (a : W → X → F) (p : Pick W X) (q : Finset W) : Prop :=
  p.src ∉ q → p.dst ∉ q → ∀ y, minor (a p.src) (a p.dst) p.row y = 0

structure Fixed (G : W → W → Prop) (a : W → X → F) (t : W → Bool)
    (ps : List (Pick W X)) (s : State W X) : Prop where
  build : Build a t s.es s.rows (· ∈ s.q)
  actual : ∀ p ∈ s.rows, G p.src p.dst
  used : ∀ p ∈ s.rows, p.src ∈ s.q ∧ p.dst ∈ s.q
  ready : ∀ p ∈ ps, Tested a p s.q
  empty : s.u = ∅

theorem Tested.mono {q q' : Finset W} (h : Tested a p q) (sub : q ⊆ q') : Tested a p q' :=
  fun hi hj => h (fun e => hi (sub e)) (fun e => hj (sub e))

theorem Fixed.pass (b : Fixed G a t ps s) (ok : Tested a p s.q) :
    Fixed G a t (p::ps) s := by
  refine { b with ready := ?_ }
  intro r hr
  rcases List.mem_cons.mp hr with rfl|h
  · exact ok
  · exact b.ready _ h

variable [DecidableEq W]

def seed (s : State W X) (p : Pick W X) (x : X) : State W X :=
  ⟨(p.src,p.dst)::s.es, ⟨p.src,p.dst,x⟩::p::s.rows, insert p.src (insert p.dst s.q), s.u⟩

theorem Fixed.seed (b : Fixed G a t ps s) (e : G p.src p.dst) (hy : a p.src p.row ≠ 0)
    (hi : p.src ∉ s.q) (hj : p.dst ∉ s.q) {x : X}
    (det : minor (a p.src) (a p.dst) x p.row ≠ 0) :
    Fixed G a t (p::ps) (Planner.seed s p x) := by
  have ne : p.src ≠ p.dst := by
    intro he
    exact det (by simp [minor,he,mul_comm])
  have step := b.build.seed ne (fresh_outside b.used hi) (fresh_outside b.used hj)
    (b.build.terminal hi) (b.build.terminal hj) hy det
  have eq : (fun k => k ∈ s.q ∨ k = p.src ∨ k = p.dst) =
      (fun k => k ∈ insert p.src (insert p.dst s.q)) := by
    funext k
    simp only [Finset.mem_insert]
    apply propext
    tauto
  rw [eq] at step
  have sub : s.q ⊆ (Planner.seed s p x).q := by
    intro k hk
    simp [Planner.seed,hk]
  have pins : p.src ∈ (Planner.seed s p x).q ∧ p.dst ∈ (Planner.seed s p x).q := by
    simp [Planner.seed]
  refine ⟨step,?_,?_,?_,b.empty⟩
  · intro r hr
    simp only [Planner.seed,List.mem_cons] at hr
    rcases hr with rfl|rfl|hr
    · exact e
    · exact e
    · exact b.actual _ hr
  · intro r hr
    simp only [Planner.seed,List.mem_cons] at hr
    rcases hr with rfl|rfl|hr
    · exact pins
    · exact pins
    · exact ⟨sub (b.used _ hr).1,sub (b.used _ hr).2⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact fun hi => (hi pins.1).elim
    · exact (b.ready _ h).mono sub

variable [DecidableEq F]

def trySeed (a : W → X → F) (D : W → List X) (p : Pick W X) (s : State W X) :=
  if p.src ∉ s.q ∧ p.dst ∉ s.q then
    match Sparse.ask a D p.src (some (p.dst,p.row)) with
    | none => s
    | some x => seed s p x
  else s

theorem Fixed.trySeed (b : Fixed G a t ps s) (d : Supports (fun x i => a i x) D)
    (e : G p.src p.dst) (hy : a p.src p.row ≠ 0) :
    Fixed G a t (p::ps) (Planner.trySeed a D p s) := by
  unfold Planner.trySeed
  split
  next h =>
    cases ask : Sparse.ask a D p.src (some (p.dst,p.row)) with
    | none =>
      apply b.pass
      intro _ _ x
      rw [minor,sub_eq_zero]
      apply Eq.symm
      apply sub_eq_zero.mp
      by_contra bad
      obtain ⟨y,eq,_⟩ := Sparse.reports d p.src (some (p.dst,p.row)) ⟨x,bad⟩
      rw [ask] at eq
      contradiction
    | some x =>
      apply b.seed e hy h.1 h.2
      exact of_decide_eq_true (List.find?_some
        (p := fun y => decide (request a p.src (some (p.dst,p.row)) y ≠ 0)) ask)
  next h => exact b.pass (fun hi hj => (h ⟨hi,hj⟩).elim)

variable [Fintype W]

def seeds (a : W → X → F) (D : W → List X) (t : W → Bool) :
    List (Pick W X) → State W X
  | [] => ⟨[],[],Finset.univ.filter (fun i => t i = false),∅⟩
  | p::l => trySeed a D p (seeds a D t l)

theorem seeds_spec (d : Supports (fun x i => a i x) D) (v : Valid G a ps) :
    Fixed G a t ps (seeds a D t ps) := by
  induction ps with
  | nil =>
    refine ⟨?_,by simp [seeds],by simp [seeds],by simp,rfl⟩
    simpa [seeds] using (Build.start (a := a) (t := t))
  | cons p ps ih =>
    exact (ih (fun x h => v x (List.mem_cons_of_mem _ h))).trySeed d
      (v _ List.mem_cons_self).1 (v _ List.mem_cons_self).2

end UMP.Shell.TreeBasis.Planner
