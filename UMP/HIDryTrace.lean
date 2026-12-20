import UMP.HIDryJoin

/-! # The untouched-region invariant on the actual mutation sequence -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u v : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

theorem Region.next (a : c.Region A s) (bank : c.Bank) (quiet : s.Quiet)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) : c.Region A t := by
  have before := bank.beforeChart (F := F)
  have good := step.ready.good
  have p := good.2.2.1
  have q := before.walks step p
  have core := before.table s ⟨good,p.tracked.table⟩
  have sp := before.space _ good
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨vir,_,_,ry,rm⟩ := core.virgin inp un
    have lab := (core.ord.slots _ _ _ slot).1
    change Walks (c.discover s k u y (c.model.edge s u (c.mate y))) at q
    change c.Region A (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) <;> rw [flag] at q
    · exact a.plain p.walks core.toCore vir (ne _ (List.mem_of_getElem? inp)) lab ry rm flag
    · let d := c.make s u y (c.pair y)
      have data := immediate_data (k := k) (d := d) core sp vir rfl lab
        (edge_iff.mp edge) (edge_iff.mp flag)
      refine a.pivot q data (fun _ => rfl) rfl ?_ ?_ ?_
      · intro z h
        change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true
        change (c.pair y z || z == d.bud || z == d.tip) = true at h
        simp only [Bool.or_eq_true] at h ⊢
        tauto
      · intro z h l
        have old := data.valid.outside h
        have out : c.pair y z = false := (make_old old).symm.trans h
        obtain ⟨w,g⟩ := Bool.or_eq_false_iff.mp out
        have nz : z ≠ y := bne_iff_ne.mp (by simpa using w)
        have nm : z ≠ c.mate y := bne_iff_ne.mp (by simpa using g)
        have nt : z ≠ (c.make s u y (c.pair y)).tip := old.2
        simpa [discover,instant,State.join,lower,State.pivot,prepare,nz,nm,nt] using l
      · intro z l
        obtain ⟨nz,nm⟩ := vir.away (.inl l)
        simp [discover,instant,State.join,lower,State.pivot,nz,nm,State.liftPath,prepare,d]
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (before.shape scan kh hh hi hj high low edge sep same).found
    change Walks (c.merge s k x y) at q
    change c.Region A (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at q ⊢
      let d := c.step s f g
      have data := m.pivot_data (k := k) core sp r quiet
      refine a.pivot q data (fun _ => rfl) rfl ?_ ?_ ?_
      · intro z ins
        change (s.known z || z == d.bud || z == d.tip) = true
        change (f.inside s z || z == d.bud || z == d.tip) = true at ins
        simp only [Bool.or_eq_true] at ins ⊢
        exact ins.imp_left (Or.imp_left (r.known z))
      · intro z h l
        have miss : z ∉ f.arms := fun hz =>
          Bool.noConfusion (h.symm.trans (m.inside (f.contains s hz)))
        have nt := (data.valid.outside h).2
        simpa [insertArm,State.join,State.install,State.batch_mem,State.pivot,miss,nt] using l
      · intro z l
        simp [insertArm,State.join,State.install,State.batch_mem,State.pivot,l]
    · have old := p.tracked
      have b := old.names.inherit_of_entry old.exits old.dormant p.simple found eq r.known
        (p.walks.entry p.simple old.dormant old.names found)
      have changed : s.bud f.left ≠ f.left := by
        intro e
        have un := b.pending.2
        rw [e,old.exits.last found] at un
        contradiction
      rw [reuse_eq eq found] at q ⊢
      refine a.join q (b.register _ _ _ _) (fun _ => rfl) (a.dirty _ changed).1
        (fun _ h => h) (fun _ h => h) r.known (fun _ _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_
      · intro z h l _
        have miss : z ∉ f.arms := fun hz => Bool.noConfusion (h.symm.trans (f.contains s hz))
        simpa [reuse,State.join,State.install,State.batch_mem,miss] using l
      · intro z l _
        simp [reuse,State.join,State.install,State.batch_mem,l]

theorem Seed.region_trace (seed : c.Seed A) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (tr : c.Changes c.ChartSource (c.start A) m s) : c.Region A s := by
  suffices c.Region A s ∧ s.Quiet from this.1
  induction tr with
  | refl => exact ⟨seed.region,quiet_start _ _⟩
  | next _ step ih =>
    refine ⟨ih.1.next bank ih.2 ne step,?_⟩
    cases step with
    | grow => exact quiet_discover ih.2 _
    | blossom => exact quiet_merge ih.2

end UMP.HI.Config
