import UMP.HIPathProofHit

/-! # Names of the dummy diagonals excluded from a path matching -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

def Tied (s : State V F) :=
  ∀ e ∈ s.dummy, s.block e.1 = s.block e.2 ∧ s.known e.1 = true ∧ s.known e.2 = true

omit [DecidableEq F] [Field F] [Fintype V] in
theorem Tied.extend (a : Tied s) {t : State V F}
    (known : ∀ z, s.known z = true → t.known z = true)
    (same : ∀ u v, s.block u = s.block v → t.block u = t.block v)
    (extra : ∀ e ∈ t.dummy, e ∉ s.dummy →
      t.block e.1 = t.block e.2 ∧ t.known e.1 = true ∧ t.known e.2 = true) :
    Tied t := by
  intro e he
  by_cases h : e ∈ s.dummy
  · obtain ⟨b,k,l⟩ := a _ h
    exact ⟨same _ _ b,known _ k,known _ l⟩
  exact extra _ he h

theorem Tied.step (a : Tied s) (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : Tied t := by
  have good := step.ready.good
  have loc := pre.table s ⟨good,good.2.2.1.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u y _ _ _ slot inp un edge =>
    obtain ⟨line,_,side,_⟩ := loc.virgin inp un
    have lab := (loc.ord.slots _ _ _ slot).1
    change Tied (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) with
    | false =>
      change Tied (c.plain s u y)
      exact a.extend (fun _ h => by simp [plain,lower,prepare,h]) ((loc.line line side).preserve u)
        (fun _ h n => (n h).elim)
    | true =>
      let d := c.make s u y (c.pair y)
      have r : c.PivotData s (c.instant s k u y d) k d :=
        immediate_data loc sp line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
      change Tied (c.instant s k u y d)
      apply a.extend r.known (fun _ _ e => Classical.byContradiction fun ne => r.register.apart ne e)
      intro e he n
      have eq := (Finset.mem_insert.mp (show e ∈ insert (d.tip,d.bud) s.dummy from he)).resolve_right n
      subst e
      exact ⟨(r.register.rewrite r.valid.t).trans (r.register.rewrite r.valid.b).symm,
        by simp [instant,State.join,lower,State.pivot],r.register.bud.1⟩
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Tied (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      have reg := m.register (k := k) loc sp r
      have v := m.valid loc.toCore sp
      apply a.extend (fun _ h => by simp [insertArm,State.join,State.install,State.pivot,h])
        (fun _ _ e => Classical.byContradiction fun ne => reg.apart ne e)
      intro e he n
      have e' := (Finset.mem_insert.mp (show e ∈ insert (d.tip,d.bud) s.dummy from he)).resolve_right n
      subst e
      exact ⟨(reg.rewrite v.t).trans (reg.rewrite v.b).symm,
        by simp [insertArm,State.join,State.install,State.pivot,d],reg.bud.1⟩
    · rw [reuse_eq eq found]
      apply a.extend (t := c.reuse s k x y f) (fun _ h => h) _ (fun _ he n => (n he).elim)
      intro u v e
      simp only [Config.reuse,State.join,State.install]
      rw [f.whole s e,e]

def maskPath (s : State V F) : State V F :=
  {s with A := fun i j => if (i,j) ∈ s.dummy ∨ (j,i) ∈ s.dummy then 0 else 1}

def Untied (s : State V F) := Wired (maskPath s)

omit [Fintype V] [DecidableEq F] in
theorem clean_iff : Adj (maskPath s).A x y ↔ (x,y) ∉ s.dummy ∧ (y,x) ∉ s.dummy := by
  simp [Adj,maskPath,or_comm]

omit [Fintype V] [DecidableEq F] in
theorem Tied.separated (a : Tied s) (diff : s.block x ≠ s.block y) :
    Adj (maskPath s).A x y :=
  clean_iff.mpr ⟨fun h => diff (a _ h).1,fun h => diff (a _ h).1.symm⟩

omit [Fintype V] [DecidableEq F] in
theorem clean_old (o : d.old x) (h : Adj (maskPath s).A x y) :
    Adj (maskPath (s.pivot d)).A x y := by
  obtain ⟨l,r⟩ := clean_iff.mp h
  simp [clean_iff,State.pivot,l,r,o.1,o.2]

omit [Fintype V] [DecidableEq F] in
theorem clean_bud (a : Tied s) (fresh : ∀ v, s.known v = true → d.old v) (o : d.old x) :
    Adj (maskPath (s.pivot d)).A x d.bud := by
  apply clean_old o
  exact clean_iff.mpr ⟨fun h => (fresh _ (a _ h).2.2).1 rfl,
    fun h => (fresh _ (a _ h).2.1).1 rfl⟩

omit [Fintype V] [DecidableEq F] in
theorem clean_tip (a : Tied s) (fresh : ∀ v, s.known v = true → d.old v) (o : d.old x) :
    Adj (maskPath (s.pivot d)).A d.tip x := by
  apply Adj.symm
  apply clean_old o
  exact clean_iff.mpr ⟨fun h => (fresh _ (a _ h).2.2).2 rfl,
    fun h => (fresh _ (a _ h).2.1).2 rfl⟩

end UMP.HI.Config
