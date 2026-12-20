import UMP.HIBoundary

/-! # Newly labeled upper vertices no longer cross a block boundary -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] {s t : State V F} {c : Config V}
  {k : ℕ} {f : Fork V} {x y z g : V} {P : State V F → Prop}

theorem Forest.arrivalParent (p : Forest s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) (n : arrivals s f z) :
    s.parent z = f.left ∨ s.parent z = f.right ∨ s.parent z ∈ f.arms := by
  have away : s.block z ≠ s.block f.left :=
    fun e => fork_misses found (p.simple _ lx) (p.simple _ ly) e n.1
  obtain ⟨a,b⟩ := p.walks.arms p.simple lx ly found
  have name := p.tracked.names.waiting _ n.2
  rcases List.mem_append.mp n.1 with high|low
  · have mem := (enter a high (Ne.symm away)).2
    rw [name,List.mem_cons] at mem
    exact mem.imp_right (fun h => .inr (List.mem_append_left _ h))
  · have mem := (enter b low (by rw [← (s.fork_spec found).1]; exact Ne.symm away)).2
    rw [name,List.mem_cons] at mem
    exact .inr (mem.imp_right (fun h => List.mem_append_right _ h))

variable [Field F] [Fintype V] [DecidableEq F]

theorem Core.reuse_boundary (a : c.Core s) (p : Forest s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (diff : f.left ≠ f.right) : Boundary (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have together (u v : V) (eq : s.block u = s.block v) : t.block u = t.block v := by
    simp only [t,Config.reuse,State.join,State.install,f.whole s eq,eq]
  refine ⟨fun z h sep => a.boundary.so2 z h (fun e => sep (together _ _ e)),?_⟩
  intro z hz up sep lab
  have un := Bool.eq_false_iff.mpr (a.boundary.entry z hz up (fun e => sep (together _ _ e)))
  have arm : z ∈ f.arms := by
    change (s.labeled z || (s.batch c f).contains z) = true at lab
    simpa [State.batch_mem,un] using lab
  have inside : f.inside s (s.parent z) = true := by
    have l : f.inside s f.left = true :=
      List.any_eq_true.mpr ⟨f.left,by simp [Fork.seeds,diff],beq_iff_eq.mpr rfl⟩
    rcases p.arrivalParent lx ly found ⟨arm,un⟩ with h|h|h
    · rw [h]; exact l
    · rw [h,← f.whole s (s.fork_spec found).1]; exact l
    · exact f.contains s h
  exact sep (State.joined _ _ _ _ _ (f.contains s arm) inside)

theorem NewArm.boundary (m : c.NewArm s f g) (loc : c.Local s) (sp : c.Space s)
    (p : Forest s) (r : c.Route s x y f) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) :
    Boundary (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  have reg : s.Register t k d.inside d.bud := m.register loc sp r
  have v := m.valid loc.toCore sp
  have read : c.model.Readout s t s.A c.base s.vl := loc.insert_read sp g
  have step := m.splice.step3 (x := x) (y := y) (f := f) (k := k)
  change Boundary t
  constructor
  · intro z hz sep adj
    exact step.so2 loc.ord m.branch v read.apart hz (bne_iff_ne.mpr sep) adj
  · intro z hz up sep lab
    have nb : z ≠ d.bud := fun e =>
      Bool.noConfusion (reg.bud.2.symm.trans (e ▸ lab))
    have nt : z ≠ d.tip := by
      intro eq
      subst z
      change (if d.tip = d.bud ∨ d.tip = d.tip then d.bud else _) = d.tip at up
      have same : d.bud = d.tip := by simpa using up
      exact v.preserved.flip v.bud_tip (congrArg c.base same)
    have known : s.known z = true := by
      change (s.known z || z == d.bud || z == d.tip) = true at hz
      simpa [nb,nt] using hz
    have upper : s.upper z = z := (step.upper _ ⟨nb,nt⟩ known).symm.trans up
    have redirect : t.parent z =
        if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z :=
      step.redirect _ ⟨nb,nt⟩ known
    rw [redirect] at sep
    split at sep
    · next h => exact sep ((reg.rewrite h.1).trans (reg.rewrite v.t).symm)
    · next h =>
      have un := Bool.eq_false_iff.mpr (loc.toCore.boundary.entry z known upper
        (fun e => sep (read_preserves read _ _ e)))
      have arm : z ∈ f.arms := by
        change (s.labeled z || z == d.tip || ((s.pivot d).batch c f).contains z) = true at lab
        simpa [State.batch_mem,State.pivot,un,nt] using lab
      have inside := m.inside (f.contains s arm)
      rcases p.arrivalParent lx ly found ⟨arm,un⟩ with e|e|e
      · exact h ⟨inside,e⟩
      · exact h ⟨inside,e.trans m.same.symm⟩
      · exact sep ((reg.rewrite inside).trans (reg.rewrite (m.inside (f.contains _ e))).symm)

theorem BeforeStep.boundary (pre : c.BeforeStep P) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (p : Forest s) : Boundary t := by
  have loc := pre.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := pre.space _ step.ready.good
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    have line := (loc.virgin inp un).1
    change Boundary (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) with
    | false => exact loc.plain_boundary sp line (ne _ (List.mem_of_getElem? inp)) flag
    | true => exact loc.instant_boundary sp line (loc.ord.slots _ _ _ slot).1 edge flag
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have lx := (loc.ord.slots _ _ _ high).1
    have ly := (loc.ord.slots _ _ _ low).1
    change Boundary (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact m.boundary loc sp p r lx ly found
    · rw [reuse_eq eq found]
      exact loc.reuse_boundary p lx ly found eq

end UMP.HI.Config
