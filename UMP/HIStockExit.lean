import UMP.HIStockPaths

/-! # Leaving each block through a labeled vertex after Blossom -/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] {c : Config V} {s t w : State V F}
  {f : Fork V} {x y z g : V} {k : ℕ}

theorem old_tail (fork : s.fork x y = some f) (px : (s.path x).Nodup)
    (py : (s.path y).Nodup) (hz : z ∈ f.arms) :
    suffix (s.path (chosen f x y z)) z ⊆ f.arms := by
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec fork
  unfold chosen
  split
  · next h =>
    rw [hi] at h
    intro u hu
    exact List.mem_append_left _ (hi.symm ▸ after_sub px h hu)
  · next h =>
    have m := (List.mem_append.mp hz).resolve_left h
    rw [lo] at m
    intro u hu
    exact List.mem_append_right _ (lo.symm ▸ after_sub py m hu)

theorem Exits.install (p : ∀ z, Leaves t (w.path z))
    (l : ∀ z ∈ f.arms, t.labeled z = true)
    (out : ∀ z, t.path z = if z ∈ w.batch c f then w.armsPath f x y z else w.path z)
    (sub : ∀ z ∈ w.batch c f, suffix (w.path (chosen f x y z)) z ⊆ f.arms) :
    Exits t := by
  apply Exits.of_leaves
  intro z
  rw [out]
  split
  · next h =>
    have labeled := l z (State.batch_mem.mp h).1
    have tail := sub z h
    unfold State.armsPath
    split
    · next hz =>
      simp only [chosen,hz,ite_true] at tail
      exact (p _).upper (fun _ mem => l _ (tail mem)) labeled
    · next hz =>
      simp only [chosen,ite_eq_right hz] at tail
      exact (p _).upper (fun _ mem => l _ (tail mem)) labeled
  · exact p z

variable [Field F] [Fintype V] [DecidableEq F]

theorem old_leaves {xs : VL V} (read : c.model.Readout s t s.A c.base xs)
    (e : Exits s) (lab : ∀ z, s.labeled z = true → t.labeled z = true) :
    ∀ z, Leaves t (s.path z) := by
  apply e.keep lab
  intro u v eq
  by_contra ne
  have h := read.apart u v (bne_iff_ne.mpr ne)
  exact (bne_iff_ne.mp h) eq

theorem Exits.reuse (e : Exits s) (a : c.Core s)
    (fork : s.fork x y = some f)
    (px : (s.path x).Nodup) (py : (s.path y).Nodup) : Exits (c.reuse s k x y f) := by
  have read : c.model.Readout s (c.reuse s k x y f) s.A c.base s.vl := by
    apply a.readout
    · rintro z (h|h) <;> simp [Config.reuse,State.join,State.install,h]
    · intro u v h
      simp only [Config.reuse,State.join,State.install]
      rw [f.whole s h,h]
  exact Exits.install (c := c) (x := x) (y := y) (f := f)
    (old_leaves read e (by intro z h; simp [Config.reuse,State.join,State.install,h]))
    (fun _ h => installed h) (fun _ => rfl)
    (fun _ h => old_tail fork px py (State.batch_mem.mp h).1)

theorem NewArm.tail (m : c.NewArm s f g) (sp : c.Space s)
    (r : c.Route s x y f) (n : arrivals s f z)
    (lab : s.labeled (chosen f x y z) = true) :
    let d := c.step s f g
    suffix ((s.pivot d).path (chosen f x y z)) z = suffix (s.path (chosen f x y z)) z := by
  let d := c.step s f g
  have old : d.old z := sp.old (.inr (r.known _ (f.contains s n.1)))
  simp only [State.pivot,State.liftPath,ite_eq_right (m.splice.fresh _ lab).2]
  split
  · next hit =>
    obtain ⟨a,b,eq,fr,_,parts⟩ := r.decomposition z n
    obtain ⟨q,rfl⟩ := parts m.same
    have tail : suffix (s.path (chosen f x y z)) f.left = q ++ z :: b := by
      rw [m.splice.meet _ lab hit,List.append_assoc] at eq
      exact List.append_cancel_left eq
    change suffix (Path.splice (s.path f.left) d.bud d.tip
      (suffix (s.path (chosen f x y z)) f.left)) z = _
    rw [eq,suffix_split fr]
    rw [eq] at tail
    rw [tail]
    have fresh : z ∉ Path.splice (s.path f.left) d.bud d.tip q := by
      simpa [Path.splice,old.1,old.2] using fr
    simpa [Path.splice] using (suffix_split (b := b) fresh)
  · rfl

theorem NewArm.exits (m : c.NewArm s f g) (sp : c.Space s) (a : c.Core s)
    (r : c.Route s x y f) (fork : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (px : (s.path x).Nodup) (py : (s.path y).Nodup) (e : Exits s) :
    Exits (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  have read : c.model.Readout s t s.A c.base s.vl := a.insert_read sp _
  have prior := old_leaves read e (by
    intro z l
    simp [t,insertArm,State.join,State.install,State.pivot,l])
  have valid := m.valid a sp
  have pair : Leaves t [d.bud,d.tip] := by
    apply Leaves.line
    · exact State.joined _ _ _ _ _ valid.b valid.t
    · simp [t,insertArm,State.join,State.install,State.pivot]
  refine Exits.install (c := c) (w := s.pivot d) (x := x) (y := y) (f := f)
    (Leaves.lift prior pair) (fun _ h => installed h) (fun _ => rfl) ?_
  intro z hz
  obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
  have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
  have lab : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  exact (m.tail sp r n lab).symm ▸ old_tail fork px py arm

end UMP.HI.Config
