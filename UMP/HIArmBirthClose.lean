import UMP.HIArmBirthPath

/-! # Reduce failed decomposition to the birth of a live upper endpoint -/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F]
    {s t : State V F} {x y z a v u g : V} {c : Config V} {P b : List V} {k m : ℕ}
    {f : Fork V} {A : V → V → F}

theorem append_piece (h : SplitArm c s z x P)
    (ka : s.known a = true) (pa : s.parent a = x)
    (lt : c.rank s x < c.rank s y)
    (late : Reverse.Later c s x (s.frag y).toFinset) (piece : InnerPiece s y) :
    SplitArm c s z y (P ++ a :: s.frag y) := by
  induction h with
  | last p => exact .cons p ka pa lt late (.last piece)
  | cons p k e l n _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .cons p k e l n (ih pa lt late)

variable [Fintype V] [DecidableEq F]

theorem Terminals.split (h : c.Terminals s) (core : c.Core s)
    (lx : s.labeled x = true) (rx : s.retired x = false) :
    ∃ z, SplitArm c s z x (s.path x) := by
  have aux (n : ℕ) : ∀ x, s.labeled x = true → s.retired x = false → c.rank s x < n →
      ∃ z, SplitArm c s z x (s.path x) := by
    induction n with
    | zero => exact fun _ _ _ e => (Nat.not_lt_zero _ e).elim
    | succ n ih =>
      intro y ly ry le
      have e := h _ ly ry
      rcases e.cut with eq|⟨a,bd,r,p⟩
      · rw [eq]
        exact ⟨_,.last e.inner⟩
      have lt := bd.lt core
      obtain ⟨z,prior⟩ := ih _ (core.ord.pred _ bd.known) r (lt.trans_le (Nat.le_of_lt_succ le))
      rw [p]
      exact ⟨z,append_piece prior bd.known rfl lt bd.later e.inner⟩
  exact aux _ x lx rx (Nat.lt_succ_self _)

/-- Only the last separator must be pending. The prefix is arbitrary. -/
theorem ArmTerminal.pending (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (tr : c.Changes c.ChartSource (c.start A) m s) (ok : c.ChartSource s)
    (active : s.Available) (inner : InnerPiece s x)
    (un : s.labeled a = false) (path : s.path x = P ++ a :: s.frag x) :
    c.ArmTerminal s x := by
  have ma : a ∈ s.path x := by rw [path]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨q,cut⟩ := pending_cut bank ne tr ok active inner.labeled ma un
  have nd := ok.2.2.1.simple _ inner.labeled
  have eq : q = s.frag x ++ [] := by
    have l : suffix (s.path x) a = q := by rw [cut.route] at nd ⊢; exact suffix_of_simple nd
    rw [List.append_nil,← l,path]
    exact suffix_of_simple (by rwa [← path])
  subst q
  have edge := ok.1.1.entry.edge _ cut.pending
  have lp : s.labeled (s.parent a) = true := ok.1.1.places.parent _ cut.pending.1
  have diff := (cut.after ok List.mem_cons_self).2.2
  have listed := (active _ lp).resolve_right (fun only => diff (only a edge.symm))
  have nr := (State.LiveSlots.trace bank ne tr).1 _ listed
  have part := ArmParts.trace bank ne tr _ inner.labeled inner.live
  exact ⟨inner,.inr ⟨a,cut.boundary ok inner.labeled part,nr,by simpa using cut.route⟩⟩

theorem ArmTerminal.old (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) (quiet : s.Quiet)
    (term : c.ArmTerminal s z) (part : c.ArmPart s z) : c.ArmTerminal t z := by
  have hop := ArmStep.mutation bank ne step
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u v scan _ _ slot inp un hit =>
    have line := (loc.virgin inp un).1
    apply term.still part loc.toCore hop
    · intro w l
      obtain ⟨a,b⟩ := line.away (.inl l)
      let d := c.make s u v (c.pair v)
      have old : d.old w := sp.old (.inl l)
      have miss : (s.path w).any d.inside = false := by
        apply List.any_eq_false.mpr
        intro i mi
        have pair := line.away (loc.paths _ l _ mi).symm
        have oi : d.old i := loc.fresh sp l mi
        rw [make_old oi]
        simp [pair.1,pair.2,Config.pair]
      change (c.discover s k u v (c.model.edge s u (c.mate v))).path w = _
      cases c.model.edge s u (c.mate v) with
      | false => simp [discover,lower,prepare,b]
      | true =>
        change (if w = c.mate v then _ else if w = v ∧ (some d.tip).isSome then _
          else (c.prepare s u v).liftPath d w) = _
        simp [a,b,State.liftPath,prepare,old.2,miss]
    · intro w kw
      let d := c.make s u v (c.pair v)
      have old : d.old w := sp.old (.inr kw)
      obtain ⟨a,b⟩ := line.away (.inr kw)
      change (c.discover s k u v (c.model.edge s u (c.mate v))).parent w = _
      cases c.model.edge s u (c.mate v) with
      | false => simp [discover,lower,prepare,pair,a,b]
      | true =>
        change (c.prepare s u v).redirect d w = _
        have out : d.inside w = c.pair v w := make_old old
        simp [State.redirect,old.1,old.2,out,prepare,pair,a,b]
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change c.ArmStep s (c.merge s k x y) at hop
    change c.ArmTerminal (c.merge s k x y) z
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact term.insert part p good.2.2.2 loc sp r found
        (loc.ord.slots _ _ _ high).1 (loc.ord.slots _ _ _ low).1 m quiet
    · rw [reuse_eq eq found] at hop ⊢
      apply term.still part loc.toCore hop _ (fun _ _ => rfl)
      exact fun _ l => (State.install_old (c := c) (paths := s.armsPath f x y)
        (ret := none) (State.old_batch (c := c) (f := f) l)).1

end UMP.HI.Config
