import UMP.HIArmBirth

/-!
# From a pending entry to a contracted separator

Only the birth test uses a block boundary. The resulting separator
test can be used after either endpoint of the parent edge has acquired
new labels in its block. The current parent need not be the original one.
-/

namespace UMP.HI.Config
open Reverse Finset
variable {V F : Type} [DecidableEq V] [Field F] {s t : State V F}
    {x y z a v u : V} {c : Config V} {b P : List V} {U : Finset V}

structure ArmBoundary (c : Config V) (s : State V F) (a x : V) : Prop where
  known : s.known a = true
  edge : Adj s.A a (s.parent a)
  label : s.labeled x = true
  members : ∀ v ∈ s.frag x, s.labeled v = true
  together : ∀ v ∈ s.frag x, s.block a = s.block v
  order : c.rank s (s.parent a) ≤ c.rank s x
  distinct : s.parent a ≠ x
  later : Reverse.Later c s (s.parent a) (s.frag x).toFinset

theorem ArmStep.rigid (step : c.ArmStep s t) (lab : ∀ v ∈ U, s.labeled v = true)
    (old : Rigid s U) : Rigid t U := by
  have pull {M : Finset (V × V)} (h : OnSupport t U M) : OnSupport s U M := by
    refine ⟨h.1,?_⟩
    intro e he
    obtain ⟨nz,l,r⟩ := h.2 e he
    rw [step.coeff _ _ (lab _ l) (lab _ r)] at nz
    exact ⟨nz,l,r⟩
  exact fun _ _ h g => old (pull h) (pull g)

theorem ArmStep.inner (step : c.ArmStep s t) (part : c.ArmPart s x)
    (h : InnerPiece s x) : InnerPiece t x := by
  refine ⟨step.labeled _ h.labeled,(step.live _ h.labeled).trans h.live,?_,?_⟩
  · rw [step.frag _ h.labeled]
    exact h.odd
  · rw [step.frag _ h.labeled]
    exact step.rigid (fun _ m => (part.member (List.mem_toFinset.mp (mem_of_mem_erase m))).1)
      h.inner

variable [Fintype V] [DecidableEq F] {m k : ℕ}

theorem ArmBoundary.lt (h : c.ArmBoundary s a x) (core : c.Core s) :
    c.rank s (s.parent a) < c.rank s x :=
  lt_of_le_of_ne h.order fun e => h.distinct
    (core.ord.unique _ _ (core.ord.pred _ h.known) h.label e)

theorem ArmBoundary.step (h : c.ArmBoundary s a x) (core : c.Core s)
    (move : c.ArmStep s t) : c.ArmBoundary t a x := by
  obtain ⟨le,ne⟩ := move.before _ _ h.known h.label (h.lt core)
  refine ⟨move.known _ h.known,move.edge _ h.known h.edge,move.labeled _ h.label,
    ?_,?_,le,ne,?_⟩ <;> rw [move.frag _ h.label]
  · exact fun _ mv => move.labeled _ (h.members _ mv)
  · exact fun _ mv => move.block _ _ (h.together _ mv)
  · intro v mv
    have mem := List.mem_toFinset.mp mv
    obtain ⟨kv,lo,no⟩ := h.later _ mv
    exact ⟨move.known _ kv,
      move.carry _ _ h.known kv (h.members _ mem) (h.together _ mem) lo no⟩

theorem ArmBoundary.trace (h : c.ArmBoundary s a x) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (tr : c.Changes c.ChartSource s m t) :
    c.ArmBoundary t a x := by
  induction tr with
  | refl => exact h
  | next _ step ih =>
    exact ih.step (bank.beforeChart.core _ step.ready.good) (ArmStep.mutation bank ne step)

theorem ArmBoundary.parent_stable (h : c.ArmBoundary s a x) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (tr : c.Changes c.ChartSource s m t)
    (la : s.labeled a = true) : t.parent a = s.parent a ∧ t.labeled a = true := by
  induction tr with
  | refl => exact ⟨rfl,la⟩
  | next tr step ih =>
    have old := h.trace bank ne tr
    have move := ArmStep.mutation bank ne step
    exact ⟨(move.fixed _ old.known ih.2 old.edge).trans ih.1,move.labeled _ ih.2⟩

theorem ArmBoundary.prepend (h : c.ArmBoundary s a x) (core : c.Core s)
    (prior : InnerPiece s (s.parent a)) (tail : SplitArm c s x y P) :
    SplitArm c s (s.parent a) y (s.frag (s.parent a) ++ a :: P) :=
  .cons prior h.known rfl (h.lt core) h.later tail

omit [Fintype V] [DecidableEq F] in
/-- To reuse the first piece of an old arm at a fresh basic cut,
only the remaining vertices need strict predecessor bounds. -/
theorem ArmBoundary.extend (h : c.ArmBoundary s a x)
    (part : c.ArmPart s y) (ly : s.labeled y = true)
    (same : ∀ v ∈ s.frag y, s.block a = s.block v)
    (lt : c.rank s (s.parent a) < c.rank s y)
    (new : ∀ v ∈ s.frag y, v ∉ s.frag x →
      s.known v = true ∧ c.rank s (s.parent a) < c.rank s (s.parent v)) :
    c.ArmBoundary s a y := by
  refine ⟨h.known,h.edge,ly,fun _ m => (part.member m).1,same,lt.le,
    fun e => lt.ne (congrArg (c.rank s) e),?_⟩
  intro v m
  by_cases old : v ∈ s.frag x
  · exact h.later _ (List.mem_toFinset.mpr old)
  obtain ⟨kv,lo⟩ := new _ (List.mem_toFinset.mp m) old
  exact ⟨kv,lo.le,fun eq => (lo.ne (congrArg (c.rank s) eq.symm)).elim⟩

theorem PendingCut.boundary (h : c.PendingCut s y a (s.frag x ++ b))
    (ok : c.ChartSource s) (lx : s.labeled x = true) (part : c.ArmPart s x) :
    c.ArmBoundary s a x := by
  obtain ⟨p,o⟩ := ok.2.2
  have core := ok.1.1.core p ok.1.2.1
  have order := ok.1.2.2
  have lp : s.labeled (s.parent a) = true := core.ord.pred _ h.pending.1
  have ch := (p.walks.path _ h.endLab).chain
  have nd := p.simple _ h.endLab
  have mx : x ∈ a :: (s.frag x ++ b) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ part.endpoint)
  have lo : c.rank s (s.parent a) ≤ c.rank s x := by
    obtain ⟨pre,last⟩ := p.walks.ends _ lp
    rw [h.route,last,List.append_assoc,List.singleton_append] at ch
    exact (arm_bound (fun _ _ => order.link o core.ord.pred)
      (List.isChain_append.mp ch).2.1 mx (fun _ m => (h.after ok m).2.2)).trans (order.label _ lx)
  refine ⟨h.pending.1,ok.1.1.entry.edge _ h.pending,lx,fun _ m => (part.member m).1,?_,lo,
    fun e => (h.after ok mx).2.2 (congrArg s.block e),?_⟩
  · intro v mv
    rw [h.route] at ch nd
    have chain := (List.isChain_append.mp ch).2.1
    have simple := (List.nodup_append.mp nd).2.1
    cases eq : s.frag x with
    | nil => simp [eq] at mv
    | cons w q =>
      rw [eq,List.cons_append] at chain simple
      have first : w ∈ s.frag x := by rw [eq]; exact List.mem_cons_self
      have ne : a ≠ w := fun e => (List.nodup_cons.mp simple).1 (e.symm ▸ List.mem_cons_self)
      exact ((List.isChain_cons_cons.mp chain).1.of_label o ne (part.member first).1).trans
        ((part.block p o lx first).trans (part.block p o lx mv).symm)
  · exact fun _ m => h.later ok _ (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp m)))

/-- Birth from an actual pending position, followed by any guarded
continuation, including one which labels it in the same block. -/
theorem boundary_from_birth (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    {A : V → V → F} (tr : c.Changes c.ChartSource (c.start A) m s)
    (ok : c.ChartSource s) (active : s.Available) (ly : s.labeled y = true)
    (lx : s.labeled x = true) (alive : s.retired x = false)
    (un : s.labeled a = false) (path : s.path y = s.path (s.parent a) ++ a :: (s.frag x ++ b))
    (next : c.Changes c.ChartSource s k t) : c.ArmBoundary t a x := by
  have ma : a ∈ s.path y := by rw [path]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨tail,cut⟩ := pending_cut bank ne tr ok active ly ma un
  have eq := (List.cons.inj (List.append_cancel_left (cut.route.symm.trans path))).2
  subst tail
  exact (cut.boundary ok lx (ArmParts.trace bank ne tr _ lx alive)).trace bank ne next

end UMP.HI.Config
