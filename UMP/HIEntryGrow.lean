import UMP.HIEntry

/-! # The two possible new pending vertices of Grow -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s : State V F} {c : Config V} {k : ℕ} {u y : V}

theorem Entry.discover (a : Entry s) (core : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) :
    Entry (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  let d := c.make s u y (c.pair y)
  let flag := c.model.edge s u (c.mate y)
  let t := c.discover s k u y flag
  let bud := if flag then d.bud else y
  have outside (z : V) (hz : s.labeled z = true ∨ s.known z = true) :
      c.pair y z = false ∧ d.old z ∧ d.inside z = false := by
    have n := line.away hz
    have o : d.old z := sp.old hz
    have b : c.pair y z = false := by simp [pair,n.1,n.2]
    refine ⟨b,o,?_⟩
    change (c.pair y z || z == d.bud || z == d.tip) = false
    simp [b,beq_eq_false_iff_ne.mpr o.1,beq_eq_false_iff_ne.mpr o.2]
  have unchanged (x : V) (hx : s.labeled x = true) : t.path x = s.path x := by
    obtain ⟨n,m⟩ := line.away (.inl hx)
    have fresh := (outside x (.inl hx)).2.1
    have miss : (s.path x).any d.inside = false :=
      List.any_eq_false.mpr fun z hz =>
        Bool.eq_false_iff.mp (outside z (core.paths _ hx _ hz).symm).2.2
    unfold t
    cases flag
    · simp [Config.discover,lower,prepare,m]
    · change (if x = c.mate y then _ else if x = y ∧ (some d.tip).isSome then _
        else (c.prepare s u y).liftPath d x) = _
      simp [n,m,State.liftPath,prepare,fresh.2,miss]
  have attach : t.parent bud = u ∧ Adj t.A bud u := by
    unfold t bud flag
    cases e : c.model.edge s u (c.mate y) with
    | false => exact ⟨by simp [Config.discover,lower,prepare,pair],(edge_iff.mp edge).symm⟩
    | true =>
      have v := immediate_valid (d := d) core sp line rfl lab (edge_iff.mp edge)
      exact ⟨by change (c.prepare s u y).redirect d d.bud = u; simp [State.redirect,d,make],
        v.links.1.symm⟩
  have prior (z : V) (hz : Pending t z) (ne : z ≠ bud) :
      Pending s z ∧ t.parent z = s.parent z := by
    have h : s.known z = true := by
      have h1 := hz.1
      have h2 := hz.2
      unfold t at h1 h2
      unfold bud at ne
      cases hf : flag <;> rw [hf] at h1 h2 ne
      · simp [Config.discover,lower,prepare,pair] at h1 h2 ne
        tauto
      · change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true at h1
        change (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = false at h2
        simp [pair] at h1 h2 ne
        tauto
    obtain ⟨out,o,i⟩ := outside z (.inr h)
    have un := hz.2
    unfold t at un ⊢
    cases hf : flag <;> rw [hf] at un
    · exact ⟨⟨h,by simp [Config.discover,lower] at un; tauto⟩,by
        simp [Config.discover,lower,prepare,out]⟩
    · refine ⟨⟨h,by simp [Config.discover,instant,State.join,lower,State.pivot] at un; tauto⟩,?_⟩
      change (c.prepare s u y).redirect d z = _
      simp [State.redirect,o.1,o.2,i,prepare,out]
  have old (x : V) (hx : s.labeled x = true) : Via t (s.path x) := by
    apply (a.path _ hx).keep
    intro z hz mem
    have h := (core.paths _ hx _ mem).symm
    have ne : z ≠ bud := by
      unfold bud
      split
      · exact (outside z h).2.1.1
      · exact (line.away h).1
    obtain ⟨b,e⟩ := prior z hz ne
    exact ⟨b,by rw [e]; exact unchanged (s.parent z) (core.ord.pred _ b.1)⟩
  have base : Via t (s.path u ++ [bud]) := by
    intro z hz mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨l,e⟩ := old _ lab z hz h
      exact ⟨l ++ [bud],by rw [e,List.append_assoc,List.cons_append]⟩
    · rw [List.mem_singleton.mp h,attach.1,unchanged _ lab]
      exact ⟨[],rfl⟩
  change Entry t
  constructor
  · intro z hz
    by_cases e : z = bud
    · rw [e,attach.1]
      exact attach.2
    obtain ⟨b,par⟩ := prior z hz e
    have adj := a.edge z b
    rw [par]
    have out := (outside z (.inr b.1)).2
    have o := (outside (s.parent z) (.inl (core.ord.pred z b.1))).2
    unfold t
    cases flag
    · exact adj
    · change Adj (d.after s.A) z (s.parent z)
      rw [Adj,Step2.same out.1 o.1 (out.2.trans o.2.symm),
        Step2.same o.1 out.1 (o.2.trans out.2.symm)]
      exact adj
  · intro x hx
    by_cases l : s.labeled x = true
    · rw [unchanged _ l]
      exact old _ l
    unfold bud at base
    unfold t at hx ⊢ base
    cases hf : flag <;> rw [hf] at hx base
    case false =>
      have e : x = c.mate y := by simpa [Config.discover,lower,prepare,l] using hx
      subst x
      change Via _ (if c.mate y = c.mate y then s.path u ++ [y,c.mate y] else _)
      rw [ite_eq_left rfl]
      simpa using
        base.append (q := [c.mate y]) (by simpa using hx)
    case true =>
      let w := c.discover s k u y true
      have tip : Via w (s.path u ++ [d.bud,d.tip]) := by
        have h : w.labeled d.tip = true := by
          change (s.labeled d.tip || d.tip == d.tip || _ || _) = true
          simp
        simpa [w] using
          base.append (q := [d.tip]) (by simpa using h)
      have labels : w.labeled y = true ∧ w.labeled (c.mate y) = true := by
        simp [w,Config.discover,instant,State.join,lower]
      change Via w (if x = c.mate y then s.path u ++ [d.bud,d.tip] ++ [y,c.mate y]
        else if x = y ∧ (some d.tip).isSome then s.path u ++ [d.bud,d.tip] ++ [c.mate y,y]
        else (c.prepare s u y).liftPath d x)
      split
      · exact tip.append (by simp [labels])
      split
      · exact tip.append (by simp [labels])
      · next n m =>
        have e : x = d.tip := by
          change (s.labeled x || x == d.tip || x == c.mate y || (x == y && true)) = true at hx
          simp at m
          simpa [l,n,m] using hx
        rw [e,State.liftPath,ite_eq_left rfl]
        exact tip

end UMP.HI.Config
