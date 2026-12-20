import UMP.HIWalkExtend

/-!
# Entry to the merged region and the paths assigned in Step 4
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] {s t w : State V F} {c : Config V}
  {x y z u v : V} {f : Fork V} {k : ℕ}

theorem Walks.cross (a : Walks s) (p : SimplePaths s) (fork : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (e : Link s u v) (out : f.inside s u = false) (inside : f.inside s v = true) :
    s.block v = v ∧ s.parent v = u ∧
      (u = f.left ∧ f.left = f.right ∨ s.block v = s.block f.left ∧ f.left ≠ f.right) := by
  have neq : s.block u ≠ s.block v := by
    intro h
    exact Bool.noConfusion (out.symm.trans ((f.whole s h).trans inside))
  obtain ⟨name,par⟩ := e.resolve_left neq
  refine ⟨name,par,?_⟩
  obtain ⟨w,hw,b⟩ := List.any_eq_true.mp inside
  have bv := beq_iff_eq.mp b
  have active (h : w ∈ f.arms) : u = f.left ∨ u = f.right := by
    obtain ⟨high,low⟩ := a.arms p lx ly fork
    have away := fun ex => fork_misses fork (p _ lx) (p _ ly) (z := w) ex h
    have parent : s.parent (s.block w) = u := by rw [← bv,name,par]
    have outside : u ∉ f.arms :=
      fun m => Bool.noConfusion (out.symm.trans (f.contains s m))
    rcases List.mem_append.mp h with hh|hl
    · have mem := (enter high hh (Ne.symm away)).2
      rw [parent] at mem
      exact .inl ((List.mem_cons.mp mem).resolve_right
        (fun m => outside (List.mem_append_left _ m)))
    · have mem := (enter low hl (by rw [← (s.fork_spec fork).1]; exact Ne.symm away)).2
      rw [parent] at mem
      exact .inr ((List.mem_cons.mp mem).resolve_right
        (fun m => outside (List.mem_append_right _ m)))
  by_cases eq : f.left = f.right
  · rw [Fork.seeds,ite_eq_left eq] at hw
    exact .inl ⟨(active hw).elim id (fun h => h.trans eq.symm),eq⟩
  · rw [Fork.seeds,ite_eq_right eq,List.mem_cons] at hw
    rcases hw with rfl|arm
    · exact .inr ⟨bv,eq⟩
    have same : s.block u = s.block f.left :=
      (active arm).elim (fun h => by rw [h]) (fun h => by rw [h,(s.fork_spec fork).1])
    have mem : f.inside s f.left = true :=
      List.any_eq_true.mpr ⟨_,by simp [Fork.seeds,eq],beq_iff_eq.mpr rfl⟩
    exact Bool.noConfusion (out.symm.trans ((f.whole s same).trans mem))

theorem walks_install (p : SimplePaths s) (fork : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (wx : w.labeled x = true) (wy : w.labeled y = true)
    (prev : ∀ z, w.labeled z = true → Track t (w.path z) z)
    (same : ∀ z ∈ w.batch c f, suffix (w.path (chosen f x y z)) z =
      suffix (s.path (chosen f x y z)) z)
    (xy : t.block x = t.block y) (whole : ∀ z ∈ f.arms, t.block z = t.block x)
    (lab : ∀ z, t.labeled z = (w.labeled z || (w.batch c f).contains z))
    (path : ∀ z, t.path z = if z ∈ w.batch c f then w.armsPath f x y z else w.path z) :
    Walks t := by
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec fork
  apply walks_of_track
  intro z hz
  rw [lab,Bool.or_eq_true,List.contains_iff_mem] at hz
  rw [path]
  split
  · next m =>
    have e := same z m
    have block := whole z (State.batch_mem.mp m).1
    unfold State.armsPath
    split
    · next h =>
      simp only [chosen,h,ite_true] at e
      apply (prev y wy).upper (xy.symm.trans block.symm)
      rw [e]
      intro v hv
      rw [hi] at h
      exact (whole _ (List.mem_append_left _ (hi.symm ▸ after_sub (p _ lx) h hv))).trans block.symm
    · next h =>
      simp only [chosen,ite_eq_right h] at e
      have low := (List.mem_append.mp (State.batch_mem.mp m).1).resolve_left h
      apply (prev x wx).upper block.symm
      rw [e]
      intro v hv
      rw [lo] at low
      exact (whole _ (List.mem_append_right _ (lo.symm ▸ after_sub (p _ ly) low hv))).trans block.symm
  · next h => exact prev z (hz.resolve_right h)

variable [Fintype V] [Field F]

theorem Walks.reuse (a : Walks s) (p : SimplePaths s) (fork : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (r : c.Route s x y f)
    (diff : f.left ≠ f.right) (name : s.block f.left = s.bud f.left) :
    Walks (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have put (v : V) (hv : f.inside s v = true) : t.block v = s.bud f.left := by
    simp [t,Config.reuse,State.join,hv]
  have stay (v : V) (hv : f.inside s v = false) : t.block v = s.block v := by
    simp [t,Config.reuse,State.join,State.install,hv]
  have old (z : V) (hz : s.labeled z = true) : Track t (s.path z) z := by
    apply (a.track hz).move
    · intro v _ h
      have out : f.inside s v = false :=
        Bool.eq_false_iff.mpr (fun b => Bool.noConfusion (h.symm.trans (r.known _ b)))
      exact ⟨stay _ out,rfl,h⟩
    · intro u _ v _ e
      cases b : f.inside s v with
      | false =>
        rcases e with eq|⟨eq,d⟩
        · exact .inl ((stay _ ((f.whole s eq).trans b)).trans (eq.trans (stay _ b).symm))
        · exact .inr ⟨(stay _ b).trans eq,d⟩
      | true =>
        cases h : f.inside s u with
        | true => exact .inl ((put _ h).trans (put _ b).symm)
        | false =>
          obtain ⟨nv,par,case⟩ := a.cross p fork lx ly e h b
          have eq := (case.resolve_left (fun m => diff m.2)).1
          exact .inr ⟨(put _ b).trans (name.symm.trans (eq.symm.trans nv)),par⟩
  exact walks_install (c := c) p fork lx ly lx ly old (fun _ _ => rfl)
    ((put _ r.left).trans (put _ (r.right (s.fork_spec fork).1 diff)).symm)
    (fun _ h => (put _ (f.contains s h)).trans (put _ r.left).symm)
    (fun _ => rfl) (fun _ => rfl)

end UMP.HI.Config
