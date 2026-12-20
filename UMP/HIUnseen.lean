import UMP.HISingleton

/-! # A still unseen input has a still unseen mate -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s t : State V F} {c : Config V} {k : ℕ} {P : State V F → Prop}
  {z x y u : V} {mask : V → Bool}

def Idle (s : State V F) (z : V) := s.known z = false ∧ s.labeled z = false

omit [Field F] [Fintype V] [DecidableEq F] in
theorem Bank.realOld (bank : c.Bank) (hz : z ∈ c.input) : (c.make s u y mask).old z :=
  ⟨fun e => bank.outside _ _ (e ▸ hz),fun e => bank.outside _ _ (e ▸ hz)⟩

omit [DecidableEq F] in
theorem Idle.grow (bank : c.Bank) (inp : z ∈ c.input) (a : Idle s z)
    (off : c.pair y z = false) (flag : Bool) : Idle (c.discover s k u y flag) z := by
  have away : z ≠ y ∧ z ≠ c.mate y := by simpa [pair] using off
  cases flag
  · simp [Idle,discover,lower,prepare,off,a.1,a.2,away.2]
  · let d := c.make s u y (c.pair y)
    have o : d.old z := bank.realOld inp
    change (s.known z || c.pair y z || z == d.bud || z == d.tip) = false ∧
      (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = false
    simp [a.1,a.2,off,away.1,away.2,o.1,o.2]

theorem Idle.merge (bank : c.Bank) (inp : z ∈ c.input) (a : Idle s z)
    (geom : c.Geometry s x y) : Idle (c.merge s k x y) z := by
  obtain ⟨f,found,r,branch⟩ := geom.found
  have miss : z ∉ f.arms :=
    fun m => Bool.noConfusion (a.1.symm.trans (r.known _ (f.contains _ m)))
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    let d := c.step s f g
    have o : d.old z := bank.realOld inp
    change (s.known z || z == d.bud || z == d.tip) = false ∧
      (s.labeled z || z == d.tip || ((s.pivot d).batch c f).contains z) = false
    simp [a.1,a.2,o.1,o.2,State.batch_mem,miss]
  · rw [reuse_eq eq found]
    simp [Idle,reuse,State.join,State.install,a.1,a.2,State.batch_mem,miss]

theorem BeforeStep.idle (pre : c.BeforeStep P) (bank : c.Bank)
    (inv : ∀ z ∈ c.input, c.mate (c.mate z) = z)
    (step : c.model.Mutation P s k t) (inp : z ∈ c.input) (hz : Idle t z) :
    Idle s z ∧ (Idle s (c.mate z) → c.mate z ∈ c.input → Idle t (c.mate z)) := by
  have core := pre.core _ step.ready.good
  have sp := pre.space _ step.ready.good
  have back {w : State V F} (read : c.model.Readout s w s.A c.base s.vl)
      (free : Idle w z) : Idle s z := by
    have h := read.unseen z (by simp [model,interface,free.1,free.2])
    simpa [model,interface,Idle] using h
  cases step with
  | @grow i j u y scan hi hj slot input un edge =>
    let flag := c.model.edge s u (c.mate y)
    have free : Idle (c.discover s k u y flag) z := hz
    have read := core.grow_read (k := k) (u := u) sp (core.virgin input un).1 flag
    refine ⟨back read free,?_⟩
    intro old mem
    have off : c.pair y z = false := by
      have h := free.1
      cases e : flag <;> rw [e] at h <;>
        simp [discover,instant,State.join,lower,State.pivot,prepare] at h <;> tauto
    have other : c.pair y (c.mate z) = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have yz : y ∈ c.input := List.mem_of_getElem? input
      apply Bool.noConfusion (off.symm.trans (pair_names.mpr (show z = y ∨ z = c.mate y from ?_)))
      rcases pair_names.mp bad with e|e
      · exact .inr ((inv z inp).symm.trans (congrArg c.mate e))
      · exact .inl ((inv z inp).symm.trans ((congrArg c.mate e).trans (inv y yz)))
    exact old.grow bank mem other _
  | blossom scan kh hh hi hj high low edge sep same =>
    have geom := pre.shape scan kh hh hi hj high low edge sep same
    obtain ⟨_,_,r⟩ := geom.raised core sp high low edge
    exact ⟨back r.read hz,fun old mem => old.merge bank mem geom⟩

theorem BeforeStep.pairs (pre : c.BeforeStep P) (bank : c.Bank)
    (inv : ∀ z ∈ c.input, c.mate (c.mate z) = z)
    (step : c.model.Mutation P s k t)
    (z : V) (inp : z ∈ c.input) (h : t.known z = false) (l : t.labeled z = false) :
    c.Virgin t z ∧ c.mate z ∈ c.input ∧ c.base (c.mate z) = c.base z ∧
    c.real z = true ∧ c.real (c.mate z) = true := by
  obtain ⟨old,stay⟩ := pre.idle bank inv step inp ⟨h,l⟩
  obtain ⟨line,mem,rest⟩ := (pre.core _ step.ready.good).pairs z inp old.1 old.2
  refine ⟨⟨?_⟩,mem,rest⟩
  rintro v (rfl|rfl)
  · exact ⟨h,l⟩
  · exact stay (line.fresh _ (.inr rfl)) mem

end UMP.HI.Config
