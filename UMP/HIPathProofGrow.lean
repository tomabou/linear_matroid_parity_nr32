import UMP.HIPathProof

/-! # Pairing through discoveries and through upper path installation -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

omit [Fintype V] [DecidableEq F] in
theorem Wired.start (c : Config V) (A : V → V → F) : Wired (c.start A) := by
  intro x hx
  change decide (x ∈ c.roots) = true at hx
  exact ⟨[],by simp [Config.start,of_decide_eq_true hx],.nil⟩

omit [Fintype V] [DecidableEq F] in
theorem Wired.lower (a : Wired s) {p : List V} {o : Option V}
    (l : OpenRoute s.A (p ++ [y,c.mate y]) (c.mate y))
    (r : o.isSome → OpenRoute s.A (p ++ [c.mate y,y]) y) :
    Wired (c.lower s p y o) := by
  intro x hx
  simp only [Config.lower] at hx ⊢
  split
  · next e => exact e.symm ▸ l
  · next ne =>
    split
    · next e => exact e.1.symm ▸ r e.2
    · next no =>
      simp [ne] at hx
      exact a x (hx.resolve_right no)

omit [Fintype V] [DecidableEq F] in
theorem OpenRoute.away (h : OpenRoute s.A (s.path x) x)
    (miss : (s.path x).any d.inside = false)
    (v : d.Valid c.base s.A) : OpenRoute (d.after s.A) (s.path x) x := by
  apply h.mono
  intro u hu z hz e
  by_contra bad
  rcases Step2.removed e bad v with a|a
  · exact List.any_eq_false.mp miss u hu a.1
  · exact List.any_eq_false.mp miss z hz a.1

theorem Wired.discover (a : Wired s) (loc : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) :
    Wired (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  cases flag : c.model.edge s u (c.mate y) with
  | false =>
    exact Wired.lower (s := c.prepare s u y) (p := s.path u) (y := y) (o := none)
      a ((a u lab).grow (edge_iff.mp edge)) (by simp)
  | true =>
    let d := c.make s u y (c.pair y)
    let t := (c.prepare s u y).pivot d
    have valid := immediate_valid (d := d) loc sp line rfl lab (edge_iff.mp edge)
    have miss (x : V) (hx : s.labeled x = true) :
        (s.path x).any d.inside = false := by
      apply List.any_eq_false.mpr
      intro z hz
      have h := (loc.paths _ hx _ hz).symm
      have n := line.away h
      have o : d.old z := sp.old h
      change (c.pair y z || z == d.bud || z == d.tip) ≠ true
      simp [pair,n.1,n.2,o.1,o.2]
    have tip : OpenRoute t.A (s.path u ++ [d.bud,d.tip]) d.tip :=
      ((a u lab).away (miss u lab) valid).grow valid.links.1
    have wt : Wired t := by
      intro x hx
      change (s.labeled x || x == d.tip) = true at hx
      change OpenRoute (d.after s.A) ((c.prepare s u y).liftPath d x) x
      by_cases eq : x = d.tip
      · subst x
        simp only [State.liftPath,ite_true,prepare]
        exact tip
      · have lx : s.labeled x = true := by simpa [eq] using hx
        simp only [State.liftPath,ite_eq_right eq,prepare,miss x lx,Bool.false_eq_true,ite_false]
        exact (a x lx).away (miss x lx) valid
    have e := edge_iff.mp flag
    have et : Adj t.A d.tip (c.mate y) :=
      (valid.tip (valid.old_of_adj e.symm)).mpr ⟨by simp [d,make,pair],e⟩
    exact Wired.lower (s := t) (c := c) (p := s.path u ++ [d.bud,d.tip]) (y := y)
      (o := some d.tip) wt (tip.grow valid.links.2.2) (fun _ => tip.grow et)

theorem Wired.suffix (a : Wired s) (ent : Entry s) (core : c.Core s)
    (simple : SimplePaths s) (r : c.Route s x y f)
    (n : arrivals s f z) (l : s.labeled (chosen f x y z) = true) :
    OpenRoute s.A (HI.suffix (s.path (chosen f x y z)) z) (chosen f x y z) := by
  have pen : Pending s z := ⟨r.known _ (f.contains s n.1),n.2⟩
  obtain ⟨p,q,h,_,_,_⟩ := r.decomposition z n
  have mem : z ∈ s.path (chosen f x y z) := by rw [h]; simp
  obtain ⟨b,hb⟩ := ent.path _ l z pen mem
  have nd := simple _ l
  have route := a _ l
  rw [hb] at nd route ⊢
  rw [suffix_of_simple nd]
  exact (route.split (a _ (core.ord.pred _ pen.1))).2

omit [Fintype V] [DecidableEq F] in
theorem Wired.install (a : Wired s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (e : Adj s.A x y) (o : Option (V × V))
    (arm : ∀ z ∈ s.batch c f,
      OpenRoute s.A (HI.suffix (s.path (chosen f x y z)) z) (chosen f x y z)) :
    Wired (s.install c (s.batch c f) (s.armsPath f x y) o) := by
  intro z hz
  change (s.labeled z || (s.batch c f).contains z) = true at hz
  change OpenRoute s.A (if z ∈ s.batch c f then s.armsPath f x y z else s.path z) z
  split
  · next m =>
    have tail := arm z m
    unfold State.armsPath
    split
    · next h =>
      simp only [chosen,h,ite_true] at tail
      exact ⟨_,rfl,(a y ly).close tail e.symm⟩
    · next h =>
      simp only [chosen,ite_eq_right h] at tail
      exact ⟨_,rfl,(a x lx).close tail e⟩
  · next h =>
    rw [Bool.or_eq_true,List.contains_iff_mem] at hz
    exact a z (hz.resolve_right h)

end UMP.HI.Config
