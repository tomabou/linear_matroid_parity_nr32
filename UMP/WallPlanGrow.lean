import UMP.WallPlanStack

/-!
# Propagate pins, then grow the free forest

A closed pinned set `q` is frozen during the second pass. The additional
seen set `u` contains the free vertices. The colour extension invariant
rules out a second root in a previously visited live component. A dead
neighbour of a live source is recorded as a leaf, never as a new root.
-/
namespace UMP.Shell.TreeBasis.Planner
open UMP.Shell.Beta

variable {W X F : Type} [Field F] {a : W → X → F} {G : W → W → Prop}
    {t : W → Bool} {ps : List (Pick W X)} {s : State W X} {i j : W}

theorem Saturated.close (h : Saturated ps s.q) (cov : Covers G a ps)
    (e : G i j) (hi : Live a i) (qi : i ∈ s.q) : j ∈ s.q := by
  obtain ⟨x,hx⟩ := cov i j e hi
  exact h _ hx qi

variable [DecidableEq W]

def pin (s : State W X) (p : Pick W X) : State W X :=
  ⟨(p.src,p.dst)::s.es,p::s.rows,insert p.dst s.q,s.u⟩

theorem pin_advance (v : Valid G a ps) :
    Advances ps (Fixed G a t ps) State.q pin := by
  intro s b p hp qi qj
  obtain ⟨e,hx⟩ := v p hp
  have step := b.build.branch (i := p.src) (j := p.dst) (fun eq => qj (eq ▸ qi))
    (fresh_outside b.used qj) (b.build.terminal qj) hx (Or.inl qi)
  have eq : (fun k => k ∈ s.q ∨ k = p.dst ∧ p.src ∈ s.q) =
      (fun k => k ∈ insert p.dst s.q) := by simp [qi,or_comm]
  rw [eq] at step
  refine ⟨⟨step,?_,?_,?_,b.empty⟩,rfl⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact e
    · exact b.actual _ h
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact ⟨Finset.mem_insert_of_mem qi,Finset.mem_insert_self _ _⟩
    · exact (b.used _ h).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  · exact fun r hr => (b.ready r hr).mono (Finset.subset_insert _ _)

def seen (s : State W X) := s.q ∪ s.u

structure Visits (G : W → W → Prop) (a : W → X → F) (t : W → Bool)
    (ps : List (Pick W X)) (s : State W X) : Prop where
  build : Build a t s.es s.rows (· ∈ s.q)
  actual : ∀ p ∈ s.rows, G p.src p.dst
  ready : ∀ p ∈ ps, Tested a p s.q
  closed : Saturated ps s.q
  used : ∀ p ∈ s.rows, p.src ∈ seen s ∧ p.dst ∈ seen s
  free : ∀ k ∈ s.u, k ∉ s.q
  flag : ∀ k ∈ s.u, ¬Live a k → Flag (tree s.es) a k
  extend : ∀ c, Keeps (tree s.es) a c →
    ∃ d, Keeps G a d ∧ ∀ k ∈ s.u, Live a k → d k = c k

theorem Fixed.visits (b : Fixed G a t ps s) (closed : Saturated ps s.q) :
    Visits G a t ps s ∧ Saturated ps (seen s) := by
  have e : seen s = s.q := by simp [seen,b.empty]
  refine ⟨⟨b.build,b.actual,b.ready,closed,?_,?_,?_,?_⟩,e.symm ▸ closed⟩
  · rw [e]
    exact b.used
  · simp [b.empty]
  · simp [b.empty]
  · exact fun _ _ => ⟨fun _ => False,fun _ _ _ _ _ => rfl,by simp [b.empty]⟩

def visit (s : State W X) (p : Pick W X) : State W X :=
  ⟨(p.src,p.dst)::s.es,p::s.rows,s.q,insert p.dst s.u⟩

theorem visit_advance (v : Valid G a ps) :
    Advances ps (Visits G a t ps) seen visit := by
  intro s b p hp src fresh
  obtain ⟨e,hx⟩ := v p hp
  have ai : Live a p.src := ⟨p.row,hx⟩
  have qj : p.dst ∉ s.q := fun h => fresh (Finset.mem_union.mpr (Or.inl h))
  have qi : p.src ∉ s.q := fun h => qj (b.closed _ hp h)
  have ui := (Finset.mem_union.mp src).resolve_left qi
  have step := b.build.branch (i := p.src) (j := p.dst) (fun he => fresh (he ▸ src))
    (fresh_outside b.used fresh) (b.build.terminal qj) hx (Or.inr (b.ready p hp qi qj))
  have eq : (fun k => k ∈ s.q ∨ k = p.dst ∧ p.src ∈ s.q) = (· ∈ s.q) := by simp [qi]
  rw [eq] at step
  have sub : ∀ k w, tree s.es k w → tree (visit s p).es k w :=
    fun _ _ he => he.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  have add : seen (visit s p) = insert p.dst (seen s) := by
    ext k
    simp [seen,visit]
  refine ⟨⟨step,?_,b.ready,b.closed,?_,?_,?_,?_⟩,add⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact e
    · exact b.actual _ h
  · rw [add]
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact ⟨Finset.mem_insert_of_mem src,Finset.mem_insert_self _ _⟩
    · exact (b.used _ h).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact qj
    · exact b.free _ h
  · intro k hk dead
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact ⟨p.src,Or.inr List.mem_cons_self,ai⟩
    · obtain ⟨w,he,hw⟩ := b.flag _ h dead
      exact ⟨w,sub _ _ he,hw⟩
  · intro c keep
    obtain ⟨d,kd,heq⟩ := b.extend c (fun k w he => keep k w (sub k w he))
    refine ⟨d,kd,?_⟩
    intro k hk live
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact (kd _ _ e ai live).symm.trans
        ((heq _ ui ai).trans (keep _ _ (Or.inl List.mem_cons_self) ai live))
    · exact heq _ h live

def root (s : State W X) (i : W) : State W X :=
  { s with u := insert i s.u }

theorem Visits.root (b : Visits G a t ps s) (sat : Saturated ps (seen s))
    (sym : ∀ i j, G i j → G j i) (cov : Covers G a ps) (hi : Live a i) (fresh : i ∉ seen s) :
    Visits G a t ps (Planner.root s i) ∧ seen (Planner.root s i) = insert i (seen s) := by
  have add : seen (Planner.root s i) = insert i (seen s) := by
    ext k
    simp [seen,Planner.root]
  have cut : Keeps G a (· ∈ seen s) := by
    intro x y e ax ay
    obtain ⟨w,hw⟩ := cov _ _ e ax
    obtain ⟨z,hz⟩ := cov _ _ (sym _ _ e) ay
    exact propext ⟨sat _ hw,sat _ hz⟩
  refine ⟨⟨b.build,b.actual,b.ready,b.closed,?_,?_,?_,?_⟩,add⟩
  · rw [add]
    exact fun p hp => (b.used p hp).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact fun h => fresh (Finset.mem_union.mpr (Or.inl h))
    · exact b.free _ h
  · intro k hk dead
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact (dead hi).elim
    · exact b.flag _ h dead
  · intro c keep
    obtain ⟨d,kd,heq⟩ := b.extend c keep
    refine ⟨fun k => if k ∈ seen s then d k else c i,?_,?_⟩
    · intro x y e ax ay
      simp only [cut x y e ax ay,kd x y e ax ay]
    · intro k hk live
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact ite_eq_right fresh
      · have seen_k : k ∈ seen s := Finset.mem_union.mpr (Or.inr h)
        exact (ite_eq_left seen_k).trans (heq _ h live)

end UMP.Shell.TreeBasis.Planner
