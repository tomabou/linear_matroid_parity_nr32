import UMP.HIDryGain

/-! # Opposite auxiliary weights cancel on each individual stored path -/

namespace UMP.HI.Config
variable {V F : Type} {c : Config V} {s t : State V F} {k : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F} {w : V → ℤ} {d : Step2 V}

def _root_.UMP.HI.State.Cancels (s : State V F) (w : V → ℤ) :=
  ∀ e ∈ s.dummy, w e.2 + w e.1 = 0

variable [DecidableEq V]

theorem aux_inserted (h : t.Cancels w)
    (eq : t.dummy = insert (d.tip,d.bud) s.dummy) :
    s.Cancels w ∧ w d.bud + w d.tip = 0 := by
  unfold State.Cancels at h
  rw [eq] at h
  exact ⟨fun e m => h e (Finset.mem_insert_of_mem m),h _ (Finset.mem_insert_self _ _)⟩

theorem Balance.auxLower (a : c.Balance s w 0) {p : List V}
    (pre : (p.map w).sum = 0) (ry : w y = 0) (rm : w (c.mate y) = 0)
    (opt : Option V) : c.Balance (c.lower s p y opt) w 0 := by
  intro z hz
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz ⊢
  split
  · simp [pre,ry,rm,price]
  split
  · simp [pre,ry,rm,price]
  · exact a _ (by tauto)

variable [Field F]

theorem Balance.auxPivot (a : c.Balance s w 0) (sum : w d.bud + w d.tip = 0)
    (m : c.Splice s d) : c.Balance (s.pivot d) w 0 := by
  intro z hz
  change ((s.liftPath d z).map w).sum = _
  unfold State.liftPath
  split
  · next e =>
    subst z
    simp [sum,a _ m.anchor,price]
  · next ne =>
    have l : s.labeled z = true := by simpa [State.pivot,ne] using hz
    split
    · next hit =>
      have eq := a z l
      conv at eq => lhs; rw [m.meet z l hit]
      simpa [Path.splice,← add_assoc (w d.bud) (w d.tip),sum] using eq
    · exact a _ l

theorem Balance.auxCut (a : c.Balance s w 0) (sum : w d.bud + w d.tip = 0)
    (sp : c.Splice s d) (lab : s.labeled u = true) (old : d.old z)
    (lp : s.labeled (s.parent z) = true) {tail : List V}
    (e : s.path u = s.path (s.parent z) ++ z :: tail) (fr : z ∉ s.path (s.parent z))
    (p : ∃ q, s.path (s.parent z) = s.path d.c ++ q) :
    CutSum ((s.pivot d).path u) w z (c.price 0 (s.parent z)) := by
  have m := a _ lp
  simp only [State.pivot,State.liftPath,ite_eq_right (sp.fresh _ lab).2]
  split
  · next hit =>
    obtain ⟨q,pre⟩ := p
    rw [pre] at e fr m
    have eq : suffix (s.path u) d.c = q ++ z :: tail := by
      rw [sp.meet _ lab hit,List.append_assoc] at e
      exact List.append_cancel_left e
    exact ⟨Path.splice (s.path d.c) d.bud d.tip q,tail,by simp [Path.splice,eq],
      by simpa [Path.splice,old.1,old.2] using fr,
      by simpa [Path.splice,← add_assoc (w d.bud) (w d.tip),sum] using m⟩
  · exact ⟨_,_,e,fr,m⟩

variable [Fintype V] [DecidableEq F]

theorem BeforeStep.auxBalance (a : c.BeforeStep P)
    (real : ∀ x, c.real x = true → w x = 0)
    (step : c.model.Mutation P s k t) (p : Forest s) (old : Origins s)
    (entry : Entry s) (ih : s.Cancels w → c.Balance s w 0)
    (cancel : t.Cancels w) : c.Balance t w 0 := by
  have loc := a.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := a.space s step.ready.good
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨line,_,_,ry,rm⟩ := loc.virgin inp un
    have lab := (loc.ord.slots _ _ _ slot).1
    change c.Balance (c.discover s k u y (c.model.edge s u (c.mate y))) w 0
    change (c.discover s k u y (c.model.edge s u (c.mate y))).Cancels w at cancel
    cases flag : c.model.edge s u (c.mate y) <;> rw [flag] at cancel
    · have prep : c.Balance (c.prepare s u y) w 0 := ih cancel
      exact prep.auxLower (p := s.path u) (by simpa [price] using ih cancel u lab)
        (real _ ry) (real _ rm) none
    · let d := c.make s u y (c.pair y)
      obtain ⟨prior,sum⟩ := aux_inserted (s := s) (d := d) cancel rfl
      have data := immediate_data (k := k) (d := d) loc sp line rfl lab
        (edge_iff.mp edge) (edge_iff.mp flag)
      have m := data.extension.toSplice
      have prep : c.Balance (c.prepare s u y) w 0 := ih prior
      have tmp : c.Splice (c.prepare s u y) d := ⟨m.budget,m.anchor,m.fresh,m.bud,m.tip,m.meet⟩
      have pre : ((s.path u ++ [d.bud,d.tip]).map w).sum = 0 := by
        simp [sum,ih prior u lab,price]
      exact (prep.auxPivot sum tmp).auxLower pre (real _ ry) (real _ rm) (some d.tip)
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high low edge sep same).found
    have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    have op := loc.bi.flip (edge_iff.mp edge)
    change c.Balance (c.merge s k x y) w 0
    change (c.merge s k x y).Cancels w at cancel
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at cancel ⊢
      let d := c.step s f g
      obtain ⟨prior,sum⟩ := aux_inserted (s := s) (d := d) cancel rfl
      have bal := ih prior
      have pv := bal.auxPivot sum m.splice
      refine pv.install (f := f) (x := x) (y := y) (by simp [State.pivot,lx])
        (by simp [State.pivot,ly]) op (some (g,d.bud)) ?_
      intro z hz
      obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
      have arr : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
      have known := r.known _ (f.contains _ arm)
      obtain ⟨_,e,frz,pre⟩ := entry.decompose p old lx ly found r.known arr
      exact ⟨_,bal.auxCut sum m.splice (by unfold chosen; split <;> assumption)
        (sp.old (.inr known)) (loc.ord.pred _ known) e frz (pre eq),
        price_flip (loc.bi.flip (r.tree _ arr)).symm⟩
    · rw [reuse_eq eq found] at cancel ⊢
      have bal := ih cancel
      refine bal.install (f := f) lx ly op none ?_
      intro z hz
      have arr : arrivals s f z := State.batch_mem.mp hz
      obtain ⟨_,e,fr,_⟩ := entry.decompose p old lx ly found r.known arr
      exact ⟨_,⟨_,_,e,fr,bal _ (loc.ord.pred _ (r.known _ (f.contains _ arr.1)))⟩,
        price_flip (loc.bi.flip (r.tree _ arr)).symm⟩

theorem aux_trace (bank : c.Bank) (real : ∀ x, c.real x = true → w x = 0)
    (root : ∀ x ∈ c.roots, w x = 0)
    {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s) :
    s.Cancels w → c.Balance s w 0 := by
  induction tr with
  | refl =>
    intro _ z l
    have mem : z ∈ c.roots := by simpa [start] using l
    simp [start,mem,root _ mem,price]
  | next _ step ih =>
    have h := step.ready.good
    exact bank.beforeChart.auxBalance real step h.2.2.1 h.2.2.2 h.1.1.entry ih

end UMP.HI.Config
