import UMP.HIPathProofMask

/-! # Propagate the exclusion of dummy diagonals through pivoting -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

theorem Untied.discover (a : Untied s) (q : Tied s) (loc : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) :
    Untied (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  unfold Untied at a ⊢
  cases flag : c.model.edge s u (c.mate y) with
  | false =>
    have free : s.known y = false := (line.fresh y (.inl rfl)).1
    have e : Adj (maskPath s).A u y := clean_iff.mpr
      ⟨fun h => Bool.noConfusion (free.symm.trans (q _ h).2.2),
       fun h => Bool.noConfusion (free.symm.trans (q _ h).2.1)⟩
    exact Wired.lower (s := maskPath (c.prepare s u y)) (c := c) (p := s.path u) (y := y) (o := none)
      a ((a u lab).grow e) (by simp)
  | true =>
    let d := c.make s u y (c.pair y)
    let t := (c.prepare s u y).pivot d
    have valid := immediate_valid (d := d) loc sp line rfl lab (edge_iff.mp edge)
    have fresh (v : V) (h : s.known v = true) : d.old v := sp.old (.inr h)
    have old (x : V) (hx : s.labeled x = true) (z : V) (hz : z ∈ s.path x) :
        d.old z := sp.old (loc.paths _ hx _ hz).symm
    have transfer (x : V) (hx : s.labeled x = true) :
        OpenRoute (maskPath t).A (s.path x) x :=
      (a x hx).mono fun z hz _ _ => clean_old (old _ hx _ hz)
    have miss (x : V) (hx : s.labeled x = true) :
        (s.path x).any d.inside = false := by
      apply List.any_eq_false.mpr
      intro z hz
      have n := line.away (loc.paths _ hx _ hz).symm
      have o := old x hx z hz
      change (c.pair y z || z == d.bud || z == d.tip) ≠ true
      simp [pair,n.1,n.2,o.1,o.2]
    have tip : OpenRoute (maskPath t).A (s.path u ++ [d.bud,d.tip]) d.tip :=
      (transfer _ lab).grow (clean_bud (s := s) q fresh valid.old_c)
    have wt : Wired (maskPath t) := by
      intro x hx
      change (s.labeled x || x == d.tip) = true at hx
      change OpenRoute (maskPath t).A ((c.prepare s u y).liftPath d x) x
      by_cases eq : x = d.tip
      · subst x
        simp only [State.liftPath,ite_true,prepare]
        exact tip
      · have lx : s.labeled x = true := by simpa [eq] using hx
        simp only [State.liftPath,ite_eq_right eq,prepare,miss x lx,Bool.false_eq_true,ite_false]
        exact transfer x lx
    have e : Adj s.A u (c.mate y) := edge_iff.mp flag
    have et := clean_tip q fresh (valid.old_of_adj e.symm)
    exact Wired.lower (s := maskPath t) (c := c) (p := s.path u ++ [d.bud,d.tip]) (y := y)
      (o := some d.tip) wt (tip.grow (clean_tip (s := s) q fresh valid.old_g)) (fun _ => tip.grow et)

theorem Untied.suffix (a : Untied s) (ent : Entry s) (core : c.Core s)
    (simple : SimplePaths s) (r : c.Route s x y f)
    (n : arrivals s f z) (l : s.labeled (chosen f x y z) = true) :
    OpenRoute (maskPath s).A (HI.suffix (s.path (chosen f x y z)) z) (chosen f x y z) := by
  have pen : Pending s z := ⟨r.known _ (f.contains s n.1),n.2⟩
  obtain ⟨p,q,h,_,_,_⟩ := r.decomposition z n
  have mem : z ∈ s.path (chosen f x y z) := by rw [h]; simp
  obtain ⟨b,hb⟩ := ent.path _ l z pen mem
  have nd := simple _ l
  have route : OpenRoute (maskPath s).A (s.path (chosen f x y z)) (chosen f x y z) := a _ l
  rw [hb] at nd route ⊢
  rw [suffix_of_simple nd]
  exact (route.split (a _ (core.ord.pred _ pen.1))).2

theorem Untied.pivot (a : Untied s) (q : Tied s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (found : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (m : c.NewArm s f g) : Untied (s.pivot (c.step s f g)) := by
  let d := c.step s f g
  have gate : Gate s (f.inside s) d.c := p.gate lx ly found m.same r.known
  have old (v : V) (lv : s.labeled v = true) (z : V) (hz : z ∈ s.path v) :
      d.inside z = f.inside s z := make_old (loc.fresh sp lv hz)
  have valid : d.Valid c.base s.A := m.valid loc.toCore sp
  have lc : s.labeled d.c = true := m.splice.anchor
  have fresh (v : V) (h : s.known v = true) : d.old v := sp.old (.inr h)
  have transfer (z : V) (lz : s.labeled z = true) :
      OpenRoute (maskPath (s.pivot d)).A (s.path z) z :=
    (a z lz).mono fun i hi _ _ => clean_old (loc.fresh sp lz hi)
  have tip := (transfer _ lc).grow (z := d.tip) (clean_bud q fresh valid.old_c)
  intro v hv
  change (s.labeled v || v == d.tip) = true at hv
  change OpenRoute (maskPath (s.pivot d)).A (s.liftPath d v) v
  by_cases eq : v = d.tip
  · subst v; simpa only [State.liftPath,ite_true] using tip
  have lv : s.labeled v = true := by simpa [eq] using hv
  simp only [State.liftPath,ite_eq_right eq]
  split
  · next met =>
    obtain ⟨z,b,hs,_⟩ := gate.first m.splice old p v lv met
    have eqn : s.path v = s.path d.c ++ z :: b := (m.splice.meet v lv met).trans
      (congrArg (s.path d.c ++ ·) hs)
    have route := transfer _ lv
    rw [eqn] at route
    obtain ⟨_,rem⟩ := route.split (transfer _ lc)
    have mem : z ∈ s.path v := by rw [eqn]; simp
    have oz : d.old z := loc.fresh sp lv mem
    have edge := clean_tip q fresh oz
    obtain ⟨q,hq,rt⟩ := rem
    rw [hs,Path.splice,hq,← List.cons_append,← List.append_assoc]
    exact ⟨_,rfl,by simpa only [List.append_assoc,List.singleton_append] using (tip.finish edge).append rt⟩
  · exact transfer v lv

end UMP.HI.Config
