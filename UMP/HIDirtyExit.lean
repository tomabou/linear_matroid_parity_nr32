import UMP.HIDirtyGate

/-! # On the two contracted arms, only the hit connects two exits -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

namespace OuterHit
variable (a : c.OuterHit s k x y)
include a

theorem separate (mu : u ∈ s.path x) (mv : v ∈ s.path y) : s.block u ≠ s.block v := by
  intro f
  have pu := ((a.forest.walks.path _ a.lx).closed mu).1
  have pv := ((a.forest.walks.path _ a.ly).closed mv).1
  rw [f] at pu
  exact a.diff _ pu pv

theorem grows (l : s.labeled v = true) (ext : ¬ s.Sealed v) (eu : ExitAt s v u) :
    c.height s u ≤ c.height s v ∧ (c.height s v ≤ c.height s u → u = v) := by
  rcases eu with rfl|⟨z,m,p,rfl⟩
  · exact ⟨le_rfl,fun _ => rfl⟩
  obtain ⟨old,le,_⟩ := a.descends l m p
  have lt : c.height s (s.parent z) < c.height s v :=
    (a.core.ord.monotone _ _ (a.core.ord.pred _ p.1) (a.core.ord.pred _ old)
      (le.trans (a.order.parent v))).trans_lt (a.asc _ old l ext)
  exact ⟨lt.le,fun h => (lt.not_ge h).elim⟩

theorem cross (eu : ExitAt s x u) (ev : ExitAt s y v) (e : Adj s.A u v) : u = x ∧ v = y := by
  obtain ⟨lu,mu⟩ := a.seen a.lx eu
  obtain ⟨lv,mv⟩ := a.seen a.ly ev
  have diff := a.separate mu mv
  have low : 2*k+1 ≤ c.height s u + c.height s v := by
    obtain ⟨p,hp⟩ := (a.active u lu).resolve_right fun h => diff (h _ e)
    obtain ⟨q,hq⟩ := (a.active v lv).resolve_right fun h => diff.symm (h _ e.symm)
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
    have a₁ : c.height s u = p := (a.core.ord.slots _ _ _ hi).2
    have a₂ : c.height s v = q := (a.core.ord.slots _ _ _ hj).2
    rw [a₁,a₂]
    rcases le_total q p with h|h
    · exact a.least p i q j ⟨h,u,v,hi,hj,edge_iff.mpr e,bne_iff_ne.mpr diff⟩
    · rw [Nat.add_comm p q]
      exact a.least q j p i ⟨h,v,u,hj,hi,edge_iff.mpr e.symm,bne_iff_ne.mpr diff.symm⟩
  have ne := a.separate (a.forest.walks.last a.lx) (a.forest.walks.last a.ly)
  obtain ⟨p,p'⟩ := a.grows a.lx (fun h => ne (h _ a.edge)) eu
  obtain ⟨q,q'⟩ := a.grows a.ly (fun h => ne.symm (h _ a.edge.symm)) ev
  have := a.sum
  exact ⟨p' (by omega),q' (by omega)⟩

omit a [DecidableEq V] [Field F] [Fintype V] [DecidableEq F] in
theorem where_exit (mu : Outer s x y u) (lu : s.labeled u = true) :
    ExitAt s x u ∨ ExitAt s y u := by
  rcases mu with f|f|f
  · exact .inl f
  · exact .inr f
  · exact Bool.noConfusion (lu.symm.trans f.2.2)

theorem ends (lu : s.labeled u = true) (lv : s.labeled v = true)
    (mu : Outer s x y u) (mv : Outer s x y v)
    (e : Adj s.A u v) : u = x ∧ v = y ∨ u = y ∧ v = x := by
  rcases where_exit mu lu with p|p <;> rcases where_exit mv lv with q|q
  · exact (a.same_arm a.lx p q e).elim
  · exact .inl (a.cross p q e)
  · exact .inr (a.cross q p e.symm).symm
  · exact (a.same_arm a.ly p q e).elim

theorem pending (mu : Outer s x y u) (lu : s.labeled u = false) :
    zone s x y u ∧ Pending s u := by
  rcases mu with f|f|f
  · exact Bool.noConfusion (lu.symm.trans (a.seen a.lx f).1)
  · exact Bool.noConfusion (lu.symm.trans (a.seen a.ly f).1)
  · exact f

end OuterHit
end UMP.HI.Config
