import UMP.HIWalkGate

/-!
# Parent links after splicing a new bud and tip
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {s t : State V F} {c : Config V}
  {x y z u v g : V} {f : Fork V} {k : ℕ} {d : Step2 V} {mask : V → Bool}

theorem Gate.lift (gate : Gate s mask d.c) (splice : c.Splice s d)
    (a : Walks s) (p : SimplePaths s)
    (whole : ∀ u v, s.block u = s.block v → mask u = mask v)
    (old : ∀ x, s.labeled x = true → ∀ z ∈ s.path x, d.inside z = mask z)
    (stay : ∀ z, d.inside z = false → t.block z = s.block z ∧
      t.parent z = s.parent z ∧ t.known z = s.known z)
    (put : ∀ z, d.inside z = true → t.block z = d.bud)
    (first : Link t d.c d.bud) (second : Link t d.bud d.tip)
    (tip : t.block d.tip = d.bud) :
    ∀ x, (s.pivot d).labeled x = true → Track t ((s.pivot d).path x) x := by
  have root := a.track splice.anchor
  have prefixTrack : Track t (s.path d.c) d.c :=
    root.keep fun z hz => stay _ ((old _ splice.anchor z hz).trans
      (gate.anchor root (p _ splice.anchor) z hz))
  have fresh := prefixTrack.pair first second
  intro x hx
  change Track t (s.liftPath d x) x
  unfold State.liftPath
  split
  · next e => subst x; exact fresh
  · next ne =>
    have lx : s.labeled x = true := by simpa [State.pivot,ne] using hx
    have walk := a.track lx
    split
    · next hit =>
      let q := suffix (s.path x) d.c
      have eq : s.path x = s.path d.c ++ q := splice.meet _ lx hit
      have nd := p _ lx
      have contact : ∃ z ∈ s.path x, mask z = true := by
        obtain ⟨z,hz,h⟩ := List.any_eq_true.mp hit
        exact ⟨z,hz,(old x lx _ hz).symm.trans h⟩
      rw [eq] at walk nd contact
      obtain ⟨away,chain,⟨b,l,head,hb⟩,⟨tail,last⟩⟩ := gate.tail root walk nd contact
      have atOld (v : V) (h : v ∈ q) : d.inside v = mask v :=
        old _ lx v (tail_sub h)
      have moved : q.IsChain (Link t) := by
        apply chain.imp_of_mem_imp
        intro u v hu hv e
        cases bv : mask v with
        | true =>
          have bu : mask u = true := Bool.eq_true_of_not_eq_false fun h =>
            away ((gate.cross u v e h bv) ▸ hu)
          exact .inl ((put _ ((atOld _ hu).trans bu)).trans (put _ ((atOld _ hv).trans bv)).symm)
        | false =>
          obtain ⟨block,parent,_⟩ := stay v ((atOld _ hv).trans bv)
          rcases e with same|⟨name,par⟩
          · have bu : mask u = false := (whole _ _ same).trans bv
            exact .inl ((stay _ ((atOld _ hu).trans bu)).1.trans (same.trans block.symm))
          · exact .inr ⟨block.trans name,parent.trans par⟩
      apply fresh.extend (q := q)
      · have step := put b ((atOld b (by rw [head]; exact List.mem_cons_self)).trans hb)
        rw [head] at moved ⊢
        exact List.isChain_cons_cons.mpr ⟨.inl (tip.trans step.symm),moved⟩
      · exact ⟨d.tip :: tail,by rw [last]; rfl⟩
    · next miss =>
      apply walk.keep
      intro z hz
      exact stay _ (Bool.eq_false_iff.mpr (fun h => miss (List.any_eq_true.mpr ⟨z,hz,h⟩)))

end UMP.HI.Config
