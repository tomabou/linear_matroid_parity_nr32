import UMP.HILocalTest

/-! # Path recursion in searches that have not allocated any auxiliary pair -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

def Plain (c : Config V) (s : State V F) :=
  s.bud = id ∧ ∀ x, s.labeled x = true →
    (s.path x = [x] ∧ c.height s x = 0) ∨
    ∃ z u, Pending s z ∧ s.parent z = u ∧ s.labeled u = true ∧
      s.path x = s.path u ++ [z,x] ∧ c.height s x = c.height s u + 1 ∧ ¬ Adj s.A u x

omit [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem Plain.apart (a : c.Plain s) (forest : Forest s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (ne : x ≠ y) :
    s.block x ≠ s.block y := by
  intro eq
  have l := (forest.tracked.names.two x y lx ly ne eq).2.2
  simp [a.1,lx] at l

theorem Plain.grow (a : c.Plain s) (core : c.Core s) (v : c.Virgin s y)
    (ne : c.mate y ≠ y) (lab : s.labeled u = true)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (miss : c.model.edge s u (c.mate y) = false) :
    c.Plain (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have prior (w) (l : s.labeled w = true) :
      t.labeled w = true ∧ t.path w = s.path w ∧ c.height t w = c.height s w := by
    simp [t,discover,lower,prepare,l,height,(v.away (.inl l)).2]
  refine ⟨a.1,?_⟩
  intro w l
  by_cases e : w = c.mate y
  · subst w
    have old := (v.fresh y (.inl rfl)).2
    refine .inr ⟨y,u,by simp [Pending,discover,lower,prepare,pair,old,Ne.symm ne],
      by simp [discover,lower,prepare,pair],(prior u lab).1,?_,?_,?_⟩
    · change t.path (c.mate y) = t.path u ++ _
      rw [(prior u lab).2.1]
      simp [t,discover,lower,prepare]
    · change c.height t _ = c.height t u + 1
      rw [(prior u lab).2.2]
      have hh := ((core.mass u lab).lower ry rm).level
      simpa [t,discover,lower,prepare,height] using hh
    · exact fun adj => Bool.noConfusion (miss.symm.trans (edge_iff.mpr adj))
  have old : s.labeled w = true := by simpa [discover,lower,prepare,e] using l
  obtain ⟨_,pw,hw⟩ := prior w old
  rcases a.2 w old with base|⟨z,b,p,par,lb,path,lev,out⟩
  · exact .inl ⟨pw.trans base.1,hw.trans base.2⟩
  obtain ⟨nz,nm⟩ := v.away (z := z) (.inr p.1)
  obtain ⟨l',pb,hb⟩ := prior b lb
  refine .inr ⟨z,b,?_,?_,l',pw.trans (path.trans (by rw [pb])),hw.trans (by rw [lev,hb]),out⟩
  · simp [Pending,discover,lower,prepare,p.1,p.2,nm]
  · simp [discover,lower,prepare,pair,nz,nm,par]

theorem Seed.plain (seed : c.Seed A) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (tr : c.Changes c.ChartSource (c.start A) m s) (zero : s.used = 0) : c.Plain s := by
  induction tr with
  | refl =>
    refine ⟨rfl,?_⟩
    intro x l
    have mem : x ∈ c.roots := by simpa [start] using l
    exact .inl (by simp [start,mem,height,Path.level,Path.mass,seed.singleton _ mem])
  | @next m s k t tr step ih =>
    have p := step.ready.good.2.2.1
    have core := step.ready.good.1.1.core p step.ready.good.1.2.1
    cases step with
    | @grow i j u y scan _ _ slot inp un edge =>
      obtain ⟨v,_,_,ry,rm⟩ := core.virgin inp un
      change (c.discover s k u y (c.model.edge s u (c.mate y))).used = 0 at zero
      change c.Plain (c.discover s k u y (c.model.edge s u (c.mate y)))
      cases e : c.model.edge s u (c.mate y) <;> rw [e] at zero
      · exact (ih zero).grow core v (ne _ (List.mem_of_getElem? inp))
          (core.ord.slots _ _ _ slot).1 ry rm e
      · contradiction
    | @blossom l i j x y scan kh hh hi hj high low edge sep same =>
      obtain ⟨f,found,r,branch⟩ := (bank.beforeChart.shape scan kh hh hi hj high low edge sep same).found
      change (c.merge s k x y).used = 0 at zero
      by_cases eq : f.left = f.right
      · obtain ⟨g,a⟩ := branch eq
        rw [a.merge found] at zero
        contradiction
      · rw [reuse_eq eq found] at zero
        exact ((ih zero).apart p (p.tracked.exits.last found) (p.tracked.exits.right found)
          eq (State.fork_spec _ found).1).elim

end UMP.HI.Config
