import UMP.HIPathBalance

/-! # Conservation under reversal of an arm with or without a new tip -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

variable {w : V → ℤ} {b : ℤ} {d : Step2 V}

def CutSum (p : List V) (w : V → ℤ) (z : V) (v : ℤ) :=
  ∃ a tail, p = a ++ z :: tail ∧ z ∉ a ∧ (a.map w).sum = v

theorem CutSum.turn {p q : List V} {v : ℤ} (a : CutSum p w z v)
    (total : (p.map w).sum + (q.map w).sum = v + c.price b z) :
    ((Path.upper q p z).map w).sum = c.price b z := by
  obtain ⟨pre,tail,rfl,fr,h⟩ := a
  rw [Path.upper_eq fr]
  simp [Path.turn] at total ⊢
  omega

theorem Balance.install (a : c.Balance t w b) (lx : t.labeled x = true)
    (ly : t.labeled y = true) (op : c.base x ≠ c.base y) (ret : Option (V × V))
    (cuts : ∀ z ∈ t.batch c f, ∃ v, CutSum (t.path (chosen f x y z)) w z v ∧
      v + c.price b z = b) :
    c.Balance (t.install c (t.batch c f) (t.armsPath f x y) ret) w b := by
  intro z hz
  simp only [State.install,Bool.or_eq_true,List.contains_iff_mem] at hz ⊢
  split
  · next h =>
    obtain ⟨v,cut,eq⟩ := cuts z h
    have tot := price_flip (b := b) op
    unfold State.armsPath
    unfold chosen at cut
    split <;> rename_i top
    · rw [ite_eq_left top] at cut
      exact cut.turn (by rw [a _ lx,a _ ly,eq,tot])
    · rw [ite_eq_right top] at cut
      exact cut.turn (by rw [a _ ly,a _ lx,eq,add_comm,tot])
  · next h => exact a _ (hz.resolve_right h)

variable [Field F]

theorem Balance.cutPivot (a : c.Balance s w b) (weights : c.Weights w b)
    (sp : c.Splice s d) (lab : s.labeled u = true) (old : d.old z)
    (lp : s.labeled (s.parent z) = true) {tail : List V}
    (e : s.path u = s.path (s.parent z) ++ z :: tail) (fr : z ∉ s.path (s.parent z))
    (p : ∃ q, s.path (s.parent z) = s.path d.c ++ q) :
    CutSum ((s.pivot d).path u) w z (c.price b (s.parent z)) := by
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
      by simpa [Path.splice,weights.dummy _ sp.bud,weights.dummy _ sp.tip] using m⟩
  · exact ⟨_,_,e,fr,m⟩

variable [Fintype V] [DecidableEq F]

theorem BeforeStep.balance (a : c.BeforeStep P) (weights : c.Weights w b)
    (step : c.model.Mutation P s k t) (p : Forest s) (old : Origins s)
    (entry : Entry s) (bal : c.Balance s w b) : c.Balance t w b := by
  have loc := a.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := a.space s step.ready.good
  cases step with
  | grow _ _ _ slot inp un edge =>
    obtain ⟨line,_,same,ry,_⟩ := loc.virgin inp un
    exact bal.discover weights loc sp line (loc.ord.slots _ _ _ slot).1 ry same edge
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high low edge sep same).found
    have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    have op := loc.bi.flip (edge_iff.mp edge)
    change c.Balance (c.merge s k x y) w b
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      have v := m.valid loc.toCore sp
      have pv := bal.pivot weights m.splice (v.sideT.trans v.side.symm)
      refine pv.install (f := f) (x := x) (y := y) (by simp [State.pivot,lx])
        (by simp [State.pivot,ly]) op (some (g,d.bud)) ?_
      intro z hz
      obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
      have arr : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
      have known := r.known _ (f.contains _ arm)
      obtain ⟨_,e,frz,pre⟩ := entry.decompose p old lx ly found r.known arr
      exact ⟨_,bal.cutPivot weights m.splice (by unfold chosen; split <;> assumption)
        (sp.old (.inr known)) (loc.ord.pred _ known) e frz (pre eq),
        price_flip (loc.bi.flip (r.tree _ arr)).symm⟩
    · rw [reuse_eq eq found]
      refine bal.install (f := f) lx ly op none ?_
      intro z hz
      have arr : arrivals s f z := State.batch_mem.mp hz
      obtain ⟨_,e,fr,_⟩ := entry.decompose p old lx ly found r.known arr
      exact ⟨_,⟨_,_,e,fr,bal _ (loc.ord.pred _ (r.known _ (f.contains _ arr.1)))⟩,
        price_flip (loc.bi.flip (r.tree _ arr)).symm⟩

theorem Seed.traceBalance (seed : c.Seed A) (bank : c.Bank) (weights : c.Weights w b)
    {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s) : c.Balance s w b := by
  induction tr with
  | refl => exact seed.balance weights
  | next _ step ih =>
    have h := step.ready.good
    exact bank.beforeChart.balance weights step h.2.2.1 h.2.2.2 h.1.1.entry ih

end UMP.HI.Config
