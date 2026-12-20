import UMP.HIArmParts

/-! # Fragment preservation by the concrete Grow and Blossom transitions -/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] {s t : State V F} {x y z u g : V}
  {c : Config V} {f : Fork V} {d : Step2 V} {k : ℕ}

theorem ArmParts.start (c : Config V) (A : V → V → F) : c.ArmParts (c.start A) := by
  intro x l _
  apply ArmPart.single (Forest.start c A) l
  simp [Config.start] at l ⊢
  exact l

variable [Field F] [Fintype V]

omit [Field F] in
theorem ArmParts.reuse (h : c.ArmParts s) (p : Forest s)
    (q : Forest (c.reuse s k x y f)) : c.ArmParts (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have stable (v : V) (l : s.labeled v = true) :
      c.height t v = c.height s v ∧ t.pos v = s.pos v ∧ t.path v = s.path v := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) l)
    exact ⟨congrArg (Path.level c.real) path,pos,path⟩
  have active (v : V) (l : s.labeled v = true) : t.labeled v = true := by
    change (s.labeled v || _) = true
    simp [l]
  have keep : c.KeepsRanks s t := by
    intro u v lu lv le
    have bound := q.tracked.table.budget
    have lim := p.tracked.table.budget
    rw [rank_le (bound _ (active u lu)).le (bound _ (active v lv)).le,
      (stable u lu).1,(stable v lv).1,(stable u lu).2.1,(stable v lv).2.1]
    exact (rank_le (lim _ lu).le (lim _ lv).le).mp le
  intro v l nr
  by_cases mem : v ∈ s.batch c f
  · apply ArmPart.fresh (retiring := none) q l (by simp)
    change (if v ∈ s.batch c f then _ else _) = _
    rw [ite_eq_left mem]
    rfl
  have old : s.labeled v = true := by
    change (s.labeled v || (s.batch c f).contains v) = true at l
    simpa [mem] using l
  have part := h v old nr
  apply part.move old _ _ keep (fun w a => (stable w a).1) active (fun _ a => a)
  · change (if v ∈ s.batch c f then _ else _) = _
    rw [ite_eq_right mem]
  · rw [(stable v old).2.2]
    exact part.suffix

variable [DecidableEq F]

/-- Locate the pending entry immediately following the pivot anchor.
This also proves it cannot belong to any all-labeled terminal segment. -/
theorem NewArm.entry_after (m : c.NewArm s f g) (p : Forest s) (o : Origins s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (fork : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (lz : s.labeled z = true) (hit : (s.path z).any (c.step s f g).inside = true) :
    ∃ b l, suffix (s.path z) f.left = b :: l ∧ s.labeled b = false ∧ s.parent b = f.left := by
  let d := c.step s f g
  have gate : Gate s (f.inside s) f.left := by
    refine ⟨m.out,?_,?_⟩
    · intro w hw
      exact Bool.eq_false_iff.mpr fun e => Bool.noConfusion (hw.symm.trans (r.known w e))
    · intro a b e out inside
      have h := (p.walks.cross p.simple fork lx ly e out inside).2.2
      exact (h.resolve_right (fun a => a.2 m.same)).1
  have met : ∃ w ∈ s.path z, f.inside s w = true := by
    obtain ⟨w,mw,e⟩ := List.any_eq_true.mp hit
    have old : d.old w := loc.fresh sp lz mw
    change (f.inside s w || w == d.bud || w == d.tip) = true at e
    exact ⟨w,mw,by simpa [old.1,old.2] using e⟩
  have eq : s.path z = s.path f.left ++ suffix (s.path z) f.left := m.splice.meet _ lz hit
  have a := p.walks.track m.splice.anchor
  have walk := p.walks.track lz
  have nd := p.simple _ lz
  rw [eq] at walk nd met
  obtain ⟨_,_,⟨b,l,first,inb⟩,_⟩ := gate.tail a walk nd met
  have link := (List.isChain_append.mp walk.1.chain).2.2 f.left
    (List.getLast?_eq_some_iff.mpr a.2) b (by simp [first])
  have same : s.block f.left ≠ s.block b := by
    intro h
    exact Bool.noConfusion (m.out.symm.trans ((f.whole s h).trans inb))
  obtain ⟨name,par⟩ := link.resolve_left same
  exact ⟨b,l,first,o.name b (r.known _ inb) name,par⟩

theorem ArmPart.lift (h : c.ArmPart s z) (m : c.NewArm s f g) (p : Forest s) (o : Origins s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (fork : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (lz : s.labeled z = true) : s.frag z <:+ s.liftPath (c.step s f g) z := by
  rw [State.liftPath,ite_eq_right (m.splice.fresh _ lz).2]
  split
  · next hit =>
    obtain ⟨b,l,first,un,_⟩ := m.entry_after p o loc sp r fork lx ly lz hit
    have tail : HI.suffix (s.path z) f.left <:+ s.path z := ⟨_,(m.splice.meet _ lz hit).symm⟩
    have sub := List.suffix_or_suffix_of_suffix h.suffix tail
    have mem : b ∈ HI.suffix (s.path z) f.left := by rw [first]; exact List.mem_cons_self
    have good := sub.resolve_right fun e => Bool.noConfusion (un.symm.trans (h.member (e.mem mem)).1)
    exact good.trans (List.suffix_append _ _)
  · exact h.suffix

theorem ArmParts.insert (h : c.ArmParts s) (p : Forest s) (o : Origins s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (fork : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (m : c.NewArm s f g) (q : Forest (c.insertArm s k x y f (c.step s f g))) :
    c.ArmParts (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  have ext : c.Extension s t d := m.splice.extend
  intro z l nr
  have prev : s.retired z = false ∧ z ≠ d.g := by simpa [insertArm,State.join,State.install,
    State.pivot,d] using nr
  by_cases mem : z ∈ w.batch c f
  · apply ArmPart.fresh (retiring := some (d.g,d.bud)) q l
    · intro a b e
      cases e
      exact prev.2
    · change (if z ∈ w.batch c f then _ else _) = _
      rw [ite_eq_left mem]
      rfl
  have path : t.path z = w.path z := (State.install_old (c := c)
    (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).1
  have eq : t.frag z = if z = d.tip then [z] else s.frag z := by
    change (if z ∈ w.batch c f then _ else _) = _
    rw [ite_eq_right mem]
    rfl
  by_cases tip : z = d.tip
  · exact ArmPart.single q l (eq.trans (ite_eq_left tip))
  have old : s.labeled z = true := by
    change (w.labeled z || (w.batch c f).contains z) = true at l
    have wl : w.labeled z = true := by simpa [mem] using l
    simpa [w,State.pivot,tip] using wl
  have part := h z old prev.1
  apply part.move old (eq.trans (ite_eq_right tip)) _ ext.keep (fun _ v => ext.prior v)
    (m.register loc sp r).keep
  · intro v a
    change (s.retired v || _) = true
    simp [a]
  · rw [path]
    exact part.lift m p o loc sp r fork lx ly old

theorem ArmParts.plain (h : c.ArmParts s) (loc : c.Local s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (q : Forest (c.discover s k u y false)) : c.ArmParts (c.discover s k u y false) := by
  let t := c.discover s k u y false
  intro x l nr
  by_cases fresh : x = c.mate y
  · apply ArmPart.single q l
    simp [discover,lower,fresh]
  have old : s.labeled x = true := by simpa [discover,lower,prepare,fresh] using l
  have stable (v) (lv : s.labeled v = true) : t.path v = s.path v := by
    simp [t,discover,lower,prepare,(line.away (.inl lv)).2]
  have part := h x old nr
  apply part.move old _ _ (line.plain loc.budget lab).keep
    (fun _ lv => congrArg (Path.level c.real) (stable _ lv)) _ (fun _ a => a)
  · simp [discover,lower,prepare,fresh]
  · rw [stable _ old]
    exact part.suffix
  · intro v lv
    simp [discover,lower,prepare,lv]

theorem ArmParts.instant (h : c.ArmParts s) (loc : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (edge : Adj s.A u y) (both : Adj s.A u (c.mate y))
    (q : Forest (c.discover s k u y true)) : c.ArmParts (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp line rfl lab edge both
  have ext := data.extension
  intro x l nr
  have prev : s.retired x = false ∧ x ≠ y := by
    simpa [discover,Config.instant,State.join,lower,State.pivot,prepare,make] using nr
  change t.labeled x = true at l
  change c.ArmPart t x
  by_cases fresh : x = c.mate y
  · subst x
    have py : t.path y = (s.path u ++ [d.bud,d.tip]) ++ [c.mate y,y] := by
      simp [t,Config.instant,State.join,lower,Ne.symm prev.2]
    have pm : t.path (c.mate y) = (s.path u ++ [d.bud,d.tip]) ++ [y,c.mate y] := by
      simp [t,Config.instant,State.join,lower]
    have ft : t.frag (c.mate y) = [d.tip,y,c.mate y] := by
      simp [t,Config.instant,State.join,lower]
    have levels := (loc.mass _ lab).immediate ext.bud ext.tip ry rm
    have lt : c.height t d.tip < c.height t (c.mate y) := by
      rw [ext.level _ (.inr rfl),ext.toSplice.level_tip]
      change c.height s u < Path.level c.real (t.path (c.mate y))
      rw [pm,levels.1.level]
      exact Nat.lt_succ_self _
    have same : c.height t y = c.height t (c.mate y) := by
      rw [height,height,py,pm,levels.1.level,levels.2.level]
    refine ⟨s.path u ++ [d.bud],[d.tip,y],by simp [ft,pm],ft,?_⟩
    intro v m
    simp [ft] at m
    rcases m with rfl|rfl|rfl
    · have labTip : t.labeled d.tip = true := by
        simp [t,Config.instant,State.join,lower,State.pivot]
      exact ⟨labTip,.inl (rank_lower q.tracked.table.budget labTip l lt)⟩
    · refine ⟨?_,.inr ⟨?_,same⟩⟩
      · simp [t,Config.instant,State.join,lower]
      · simp [t,Config.instant,State.join,lower,State.pivot,d,make]
    · exact ⟨l,.inl le_rfl⟩
  by_cases tip : x = d.tip
  · apply ArmPart.single q l
    change t.frag x = [x]
    simp only [t,Config.instant,State.join,lower,State.pivot,ite_eq_right fresh,
      ite_eq_right prev.2,ite_eq_left tip]
  have old : s.labeled x = true := by
    simpa [t,Config.instant,State.join,lower,State.pivot,prepare,prev.2,fresh,tip] using l
  have miss : (s.path x).any d.inside = false := by
    simp only [List.any_eq_false]
    intro v hv
    have n := line.away (loc.paths _ old _ hv).symm
    have o : d.old v := loc.fresh sp old hv
    change ¬ (c.pair y v || v == d.bud || v == d.tip) = true
    simp [pair,n.1,n.2,o.1,o.2]
  have part := h x old prev.1
  have path : t.path x = s.path x := by
    simp only [t,Config.instant,State.join,lower,State.pivot,State.liftPath,prepare,
      ite_eq_right fresh,ite_eq_right (not_and.mpr (fun h => (prev.2 h).elim)),
      ite_eq_right tip,miss,Bool.false_eq_true,ite_false]
  have eq : t.frag x = s.frag x := by
    simp [t,Config.instant,State.join,lower,State.pivot,prepare,prev.2,fresh,tip]
  apply part.move old eq _ ext.keep (fun _ v => ext.prior v) data.register.keep
  · intro v a
    change (s.retired v || _) = true
    simp [a]
  · rw [path]
    exact part.suffix

theorem ArmParts.step (h : c.ArmParts s) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) : c.ArmParts t := by
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  obtain ⟨p,o⟩ := good.2.2
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  have q := pre.forest ne step p
  cases step with
  | @grow i j u v scan _ _ slot inp un hit =>
    obtain ⟨line,_,_,ry,rm⟩ := loc.virgin inp un
    have lab := (loc.ord.slots _ _ _ slot).1
    change Forest (c.discover s k u v (c.model.edge s u (c.mate v))) at q
    change c.ArmParts (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases flag : c.model.edge s u (c.mate v) with
    | false =>
      rw [flag] at q
      exact h.plain loc line lab q
    | true =>
      rw [flag] at q
      exact h.instant loc sp line lab ry rm (edge_iff.mp hit) (edge_iff.mp flag) q
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have lx := (loc.ord.slots _ _ _ high).1
    have ly := (loc.ord.slots _ _ _ low).1
    change Forest (c.merge s k x y) at q
    change c.ArmParts (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at q ⊢
      exact h.insert p o loc sp r found lx ly m q
    · rw [reuse_eq eq found] at q ⊢
      exact h.reuse p q

theorem ArmParts.trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    {A : V → V → F} {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s) :
    c.ArmParts s := by
  induction tr with
  | refl => exact .start _ _
  | next _ step ih => exact ih.step bank ne step

end UMP.HI.Config
