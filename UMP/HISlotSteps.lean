import UMP.HISlotOrder

/-! # The first contact in the actual lower scan -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem BeforeStep.slotOrder (pre : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (a : c.Locations s) (o : SlotOrder s) : SlotOrder t := by
  have ok := step.ready.good
  have loc := pre.table s ⟨ok,p.tracked.table⟩
  have sp := pre.space _ ok
  have tab := p.tracked.table
  cases step with
  | @grow i j u y scan hi hj slot inp un edge =>
    have line := (loc.virgin inp un).1
    have lab : s.labeled u = true := (loc.ord.slots _ _ _ slot).1
    have prep : c.Locations (c.prepare s u y) := a.prepare lab
    have off := (line.fresh _ (.inl rfl)).2
    have mate : s.labeled (c.mate y) = false := (line.fresh _ (.inr rfl)).2
    change SlotOrder (c.discover s k u y (c.model.edge s u (c.mate y)))
    have op : SlotOrder (c.prepare s u y) := o
    cases flag : c.model.edge s u (c.mate y) with
    | false => exact op.lower prep tab.budget ⟨off,mate⟩ (s.path u) none
    | true =>
      let d := c.make s u y (c.pair y)
      let w := c.prepare s u y
      have data := immediate_data (k := k) (d := d) loc sp line rfl lab
        (edge_iff.mp edge) (edge_iff.mp flag)
      have b := data.extension.toSplice
      have m : c.Splice w d := ⟨b.budget,b.anchor,b.fresh,b.bud,b.tip,b.meet⟩
      have budget := ((tab.prepare (c := c) (u := u) (y := y)).pivot (d := d) m.anchor).budget
      have oy : y ≠ d.tip := (data.valid.old_of_adj (edge_iff.mp edge).symm).2
      have om : c.mate y ≠ d.tip := (data.valid.old_of_adj (edge_iff.mp flag).symm).2
      exact (op.pivot prep m).lower (y := y) (prep.pivot m) budget (by simp [State.pivot,prepare,off,mate,oy,om])
        (s.path u ++ [d.bud,d.tip]) (some d.tip)
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,_,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change SlotOrder (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      exact (o.pivot a m.splice).install (a.pivot m.splice) (tab.pivot (d := d) m.splice.anchor).budget
        f ((s.pivot d).armsPath f x y) (some (g,d.bud))
    · rw [reuse_eq eq found]
      exact o.install a tab.budget f (s.armsPath f x y) none

omit [DecidableEq V] [Field F] [Fintype V] [DecidableEq F] in
theorem SlotOrder.le (o : SlotOrder s) (a : s.vl.read k i = some x)
    (b : s.vl.read k j = some y) (le : i ≤ j) : s.pos x ≤ s.pos y := by
  rcases le.eq_or_lt with rfl|lt
  · rw [Option.some.inj (a.symm.trans b)]
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
  exact List.pairwise_iff_getElem.mp (o k) i j hi hj lt

def FirstLine (c : Config V) (s : State V F) (u y : V) :=
  ∀ x z, (c.model (F := F)).line y x → s.labeled z = true → Adj s.A x z →
    c.rank s u ≤ c.rank s z

theorem SlotOrder.first (o : SlotOrder s) (loc : c.Local s) (active : s.Available)
    (scan : c.model.Growing P k i j s) (slot : c.model.vl s k i = some u)
    (inp : (c.model (F := F)).input j = some y) (un : c.model.unseen s y = true) :
    c.FirstLine s u y := by
  obtain ⟨line,mem,_⟩ := loc.virgin inp un
  intro x z hx l e
  obtain ⟨kx,lx⟩ := line.fresh x hx
  have openx : c.model.unseen s x = true := by simp [model,interface,kx,lx]
  have mx : x ∈ c.input := hx.elim (fun eq => eq.symm ▸ List.mem_of_getElem? inp)
    (fun eq => eq.symm ▸ mem)
  obtain ⟨b,ib⟩ := List.mem_iff_getElem?.mp mx
  have listed := (active z l).resolve_right fun sealed => by
    have eq := loc.single x kx z (sealed x e.symm)
    exact Bool.noConfusion (lx.symm.trans (eq ▸ l))
  obtain ⟨q,mq⟩ := listed
  obtain ⟨a,ea⟩ := List.mem_iff_getElem?.mp mq
  have hz : c.model.vl s q a = some z := ea
  have cur := scan.free q a b ⟨z,x,hz,ib,openx,edge_iff.mpr e.symm⟩
  obtain ⟨lu,eu⟩ := loc.ord.slots _ _ _ slot
  have ez : c.height s z = q := (loc.ord.slots _ _ _ hz).2
  change c.height s u = k at eu
  rw [rank_le (loc.budget _ lu).le (loc.budget _ l).le,eu,ez]
  rcases cur with lt|⟨rfl,le⟩
  · exact .inl lt
  · exact .inr ⟨rfl,o.le slot hz (by omega)⟩

end UMP.HI.Config
