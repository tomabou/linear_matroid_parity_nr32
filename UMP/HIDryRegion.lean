import UMP.HIWaveObstruction

/-! # Outside the auxiliary blocks the original chart still applies -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u v : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

def Clear (s : State V F) (z : V) := s.bud z = z ∧ ¬ OnDummy s z
def CleanPath (s : State V F) (x : V) := ∀ z ∈ s.path x, Clear s z

structure Region (c : Config V) (A : V → V → F) (s : State V F) : Prop where
  dirty : ∀ z, s.bud z ≠ z → OnDummy s (s.bud z) ∧ s.block z = s.bud z ∧ s.known z = true
  same : ∀ z w, Clear s z → Clear s w → s.A z w = A z w
  route : ∀ x, s.labeled x = true → CleanPath s x →
    (s.path x = [x] ∧ c.height s x = 0) ∨
    ∃ z u, Pending s z ∧ s.parent z = u ∧ s.labeled u = true ∧
      s.path x = s.path u ++ [z,x] ∧ c.height s x = c.height s u + 1 ∧ ¬ Adj A u x

omit [Fintype V] [DecidableEq F] in
theorem Seed.region (a : c.Seed A) : c.Region A (c.start A) := by
  refine ⟨fun _ h => (h rfl).elim,fun _ _ _ _ => rfl,?_⟩
  intro x l _
  have mem : x ∈ c.roots := by simpa [start] using l
  exact .inl (by simp [start,mem,height,Path.level,Path.mass,a.singleton _ mem])

omit [Field F] [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem Walks.last (p : Walks s) (l : s.labeled x = true) : x ∈ s.path x := by
  obtain ⟨_,e⟩ := p.ends _ l
  rw [e]
  exact List.mem_append_right _ List.mem_cons_self

omit [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem Region.clean (a : c.Region A s) (p : Walk s (s.path x))
    (no : ∀ z ∈ s.path x, ¬ OnDummy s z) : CleanPath s x := by
  intro z m
  refine ⟨?_,no _ m⟩
  by_contra h
  have e := (p.closed m).1
  rw [(a.dirty z h).2.1] at e
  exact no _ e (a.dirty z h).1

omit [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem Region.adj (a : c.Region A s) (hx : Clear s x) (hy : Clear s y) :
    Adj s.A x y ↔ Adj A x y := by rw [Adj,Adj,a.same _ _ hx hy,a.same _ _ hy hx]

theorem Region.plain (a : c.Region A s) (p : Walks s) (core : c.Core s)
    (vir : c.Virgin s y) (ne : c.mate y ≠ y) (lab : s.labeled u = true)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (miss : c.model.edge s u (c.mate y) = false) :
    c.Region A (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have prior (w) (l : s.labeled w = true) :
      t.labeled w = true ∧ t.path w = s.path w ∧ c.height t w = c.height s w := by
    simp [t,discover,lower,prepare,l,height,(vir.away (.inl l)).2]
  refine ⟨?_,a.same,?_⟩
  · intro z hz
    obtain ⟨d,e,h⟩ := a.dirty _ hz
    obtain ⟨nz,nm⟩ := vir.away (.inr h)
    exact ⟨d,by simp [discover,lower,prepare,pair,nz,nm,e],
      by simp [discover,lower,prepare,h]⟩
  intro w l clean
  by_cases e : w = c.mate y
  · subst w
    have old := (vir.fresh y (.inl rfl)).2
    have eq : t.path (c.mate y) = s.path u ++ [y,c.mate y] := by simp [t,discover,lower,prepare]
    have cu : Clear s u := clean _ (by rw [eq]; exact List.mem_append_left _ (p.last lab))
    have cw : Clear s (c.mate y) := clean _ (by rw [eq]; simp)
    refine .inr ⟨y,u,by simp [Pending,discover,lower,prepare,pair,old,Ne.symm ne],
      by simp [discover,lower,prepare,pair],(prior u lab).1,?_,?_,?_⟩
    · change t.path (c.mate y) = t.path u ++ _
      rw [eq,(prior u lab).2.1]
    · change c.height t _ = c.height t u + 1
      rw [(prior u lab).2.2]
      have hh := ((core.mass u lab).lower ry rm).level
      simpa [t,discover,lower,prepare,height] using hh
    · exact fun adj => Bool.noConfusion (miss.symm.trans (edge_iff.mpr ((a.adj cu cw).mpr adj)))
  have old : s.labeled w = true := by simpa [discover,lower,prepare,e] using l
  obtain ⟨_,pw,hw⟩ := prior w old
  have prev : CleanPath s w := fun z m => clean z (pw.symm ▸ m)
  rcases a.route w old prev with base|⟨z,b,q,par,lb,path,lev,out⟩
  · exact .inl ⟨pw.trans base.1,hw.trans base.2⟩
  obtain ⟨nz,nm⟩ := vir.away (z := z) (.inr q.1)
  obtain ⟨l',pb,hb⟩ := prior b lb
  refine .inr ⟨z,b,?_,?_,l',pw.trans (path.trans (by rw [pb])),hw.trans (by rw [lev,hb]),out⟩
  · simp [Pending,discover,lower,prepare,q.1,q.2,nm]
  · simp [discover,lower,prepare,pair,nz,nm,par]

end UMP.HI.Config
