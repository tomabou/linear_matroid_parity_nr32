import UMP.HIStampJoined

/-!
# Shared-bud recognition by the last vertex of a block

A sufficient path property for the remaining fork test is that paths
leave a block through a labeled vertex. Under this local condition the
last common block cannot have an uninitialized tip and bud. The proof
propagates the meaning of equal stored names through every update.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} {s t : State V F} {c : Config V}
    {f : Fork V} {x y : V} {k : ℕ} {P : State V F → Prop}

def Exits (s : State V F) : Prop :=
  ∀ x a z b, s.path x = a ++ z :: b → s.labeled z = false →
    ∃ w ∈ b, s.block w = s.block z

def DefaultNames (s : State V F) : Prop :=
  ∀ z, s.tip z = s.bud z → s.bud z = z

variable [DecidableEq V]

theorem Exits.last (e : Exits s) (found : s.fork x y = some f) : s.labeled f.left = true := by
  obtain ⟨same,⟨a,b,split,miss⟩,⟨u,v,path,_⟩,_⟩ := s.fork_spec found
  apply Bool.eq_true_of_not_eq_false
  intro bad
  obtain ⟨w,hw,he⟩ := e _ _ _ _ split bad
  have shared : s.meets w y = true := by
    refine List.any_eq_true.mpr ⟨f.right,?_,beq_iff_eq.mpr (he.trans same)⟩
    rw [path]
    exact List.mem_append_right _ List.mem_cons_self
  exact Bool.noConfusion (shared.symm.trans (miss w hw))

omit [DecidableEq V] in
theorem DefaultNames.update (h : DefaultNames s) {mask : V → Bool} {tip bud : V}
    (ne : tip ≠ bud)
    (names : ∀ z, t.tip z = (if mask z then tip else s.tip z) ∧
      t.bud z = (if mask z then bud else s.bud z)) : DefaultNames t := by
  intro z
  rw [(names z).1,(names z).2]
  split
  · exact fun e => (ne e).elim
  · exact h z

variable [Field F] [Fintype V] [DecidableEq F]

theorem SearchTree.nontrivial (tree : c.SearchTree P) (ex : Exits s) (ok : P s)
    (base : DefaultNames s) (found : s.fork x y = some f) (r : c.Route s x y f)
    (diff : f.left ≠ f.right) : s.tip f.left ≠ s.bud f.left := by
  intro eq
  have pending := (tree.inheritBud ok found r diff).pending.2
  rw [base _ eq,ex.last found] at pending
  contradiction

theorem SearchTree.defaults (tree : c.SearchTree P) (ex : Exits s)
    (step : c.model.Mutation P s k t) (base : DefaultNames s) : DefaultNames t := by
  have sp := tree.inv.space s step.ready.good
  have different (u v : V) (mask : V → Bool) :
      (c.make s u v mask).tip ≠ (c.make s u v mask).bud := by
    intro eq
    have e := congrArg c.base eq
    simp [make,sp.side] at e
  cases step with
  | @grow i j u v a =>
    change DefaultNames (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases c.model.edge s u (c.mate v)
    · exact base
    · exact base.update (mask := (c.make s u v (c.pair v)).inside)
        (different u v (c.pair v)) (fun _ => ⟨rfl,rfl⟩)
  | @blossom h i j u v a kh hh hi hj high low hit sep same =>
    obtain ⟨w,eq,r,branch⟩ := (tree.inv.shape a kh hh hi hj high low hit sep same).found
    change DefaultNames (c.merge s k u v)
    by_cases diff : w.left ≠ w.right
    · rw [reuse_eq diff eq]
      exact base.update (mask := w.inside s)
        (tree.nontrivial ex a.good base eq r diff) (fun _ => ⟨rfl,rfl⟩)
    · obtain ⟨g,new⟩ := branch (not_not.mp diff)
      rw [new.merge eq]
      exact base.update (mask := (c.step s w g).inside)
        (different w.left g (w.inside s)) (fun _ => ⟨rfl,rfl⟩)

theorem SearchTree.with_defaults (tree : c.SearchTree P) (ex : ∀ s, P s → Exits s) :
    c.SearchTree (fun s => P s ∧ DefaultNames s) where
  table s h := tree.table s h.1
  quiet s h := tree.quiet s h.1
  inheritBud _ _ _ _ h := tree.inheritBud h.1
  inv := {
    core := fun s h => tree.inv.core s h.1
    space := fun s h => tree.inv.space s h.1
    shape := fun {_ _ _ _ _ _ _} a => tree.inv.shape ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩
    safe := by
      intro s k t m
      have prior : c.model.Mutation P s k t := by
        cases m with
        | grow a i j u v b e =>
          exact .grow ⟨a.good.1,a.fits,a.edge,a.free⟩ i j u v b e
        | blossom a kh hh i j u v b e h =>
          exact .blossom ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩ kh hh i j u v b e h
      exact ⟨tree.inv.safe prior,tree.defaults (ex _ m.ready.good.1) prior m.ready.good.2⟩
  }

theorem SearchTree.forked (tree : c.SearchTree P) (ex : ∀ s, P s → Exits s) :
    c.Forked (fun s => P s ∧ DefaultNames s) :=
  fun _ _ _ _ h => tree.nontrivial (ex _ h.1) h.1 h.2

end UMP.HI.Config

namespace UMP.HI.Reverse
open Frozen Dictionary Augment

variable {F : Type} [Field F] [DecidableEq F] {n r k N : ℕ}
    {A : PairMatrix F r n} {s : UMP.Selection n} {Z : Finset (Fin r)}

theorem joined_exits (h : Completed A s Z)
    {Q : State (Vertex n r (N+1)) F → Prop} {w : State (Vertex n r (N+1)) F}
    (tree : (setup s Z N).SearchTree Q) (ex : ∀ s, Q s → Config.Exits s)
    (ok : Q ((setup s Z N).start (padded h (N+1))))
    (stop : (setup s Z N).before (padded h (N+1)) k = .done w) :
    Result h (embed n r (N+1)) (setup s Z N) w k :=
  joined_tracked h (tree.with_defaults ex) (tree.forked ex) ⟨ok,fun _ _ => rfl⟩ stop

end UMP.HI.Reverse
