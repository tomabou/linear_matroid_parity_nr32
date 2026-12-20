import UMP.HIDirtyExit

/-! # No closed set survives on the actual inter-block vertices -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem OuterHit.parent (a : c.OuterHit s k x y) (m : Outer s x y z)
    (l : s.labeled z = false) :
    Pending s z ∧ s.labeled (s.parent z) = true ∧ Outer s x y (s.parent z) ∧
      s.parent z ≠ x ∧ s.parent z ≠ y := by
  obtain ⟨mem,pend⟩ := a.pending m l
  refine ⟨pend,a.core.ord.pred _ pend.1,?_,?_⟩
  · rcases mem with h|h
    · exact .inl (.inr ⟨z,h,pend,rfl⟩)
    · exact .inr (.inl (.inr ⟨z,h,pend,rfl⟩))
  · rcases mem with h|h
    · obtain ⟨p,n⟩ := a.forest.parent_mem a.entry a.lx h l
      exact ⟨n,fun e => a.diff _ p (e.symm ▸ a.forest.walks.last a.ly)⟩
    · obtain ⟨p,n⟩ := a.forest.parent_mem a.entry a.ly h l
      exact ⟨fun e => a.diff _ (e.symm ▸ a.forest.walks.last a.lx) p,n⟩

theorem OuterHit.injective (a : c.OuterHit s k x y) (mz : Outer s x y z)
    (mw : Outer s x y w) (pz : Pending s z) (pw : Pending s w)
    (eq : s.parent z = s.parent w) : z = w := by
  have same (v) (lv : s.labeled v = true) (hz : z ∈ s.path v) (hw : w ∈ s.path v) :
      z = w := by
    obtain ⟨_,e⟩ := a.entry.path _ lv _ pz hz
    obtain ⟨_,d⟩ := a.entry.path _ lv _ pw hw
    rw [eq] at e
    exact (List.cons.inj (List.append_cancel_left (e.symm.trans d))).1
  rcases (a.pending mz pz.2).1 with h|h <;> rcases (a.pending mw pw.2).1 with g|g
  · exact same _ a.lx h g
  · have m := (a.forest.parent_mem a.entry a.lx h pz.2).1
    rw [eq] at m
    exact (a.diff _ m (a.forest.parent_mem a.entry a.ly g pw.2).1).elim
  · have m := (a.forest.parent_mem a.entry a.ly h pz.2).1
    rw [eq] at m
    exact (a.diff _ (a.forest.parent_mem a.entry a.lx g pw.2).1 m).elim
  · exact same _ a.ly h g

theorem OuterHit.smaller (a : c.OuterHit s k x y) (mz : Outer s x y z)
    (mw : Outer s x y w) (lz : s.labeled z = false)
    (ne : w ≠ z) (e : Adj s.A (s.parent z) w) :
    s.labeled w = false ∧ c.rank s (s.parent w) < c.rank s (s.parent z) := by
  obtain ⟨pz,lp,mp,nx,ny⟩ := a.parent mz lz
  have lw : s.labeled w = false := by
    apply Bool.eq_false_iff.mpr
    intro l
    rcases a.ends lp l mp mw e with h|h
    · exact nx h.1
    · exact ny h.1
  obtain ⟨pw,lw',_⟩ := a.parent mw lw
  have le : c.rank s (s.parent w) ≤ c.rank s (s.parent z) :=
    a.core.ord.so1 _ _ pw.1 lp e.symm
  exact ⟨lw,lt_of_le_of_ne le fun eq => ne
    (a.injective mw mz pw pz (a.core.ord.unique _ _ lw' lp eq))⟩

open Finset
theorem OuterHit.empty (a : c.OuterHit s k x y) {S : Finset V}
    (sub : ∀ z ∈ S, Outer s x y z)
    (closed : ∀ z ∈ S, ∀ u, Outer s x y u → Adj s.A u z →
      ∃ w ∈ S, w ≠ z ∧ Adj s.A u w) : S = ∅ := by
  have lab (v) (hv : v ∈ S) : s.labeled v = true := by
    by_contra! fail
    let D := S.filter (fun z => s.labeled z = false)
    have non : D.Nonempty := ⟨v,mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fail⟩⟩
    obtain ⟨z,hz,least⟩ := D.exists_min_image (fun w => c.rank s (s.parent w)) non
    obtain ⟨mem,lz⟩ := mem_filter.mp hz
    obtain ⟨pz,_,mp,_⟩ := a.parent (sub _ mem) lz
    obtain ⟨w,hw,diff,e⟩ := closed _ mem _ mp (a.entry.edge _ pz).symm
    obtain ⟨lw,lt⟩ := a.smaller (sub _ mem) (sub _ hw) lz diff e
    exact lt.not_ge (least w (mem_filter.mpr ⟨hw,lw⟩))
  by_contra ne
  obtain ⟨v,hv,greatest⟩ := S.exists_max_image (c.rank s) (nonempty_iff_ne_empty.mpr ne)
  have lv := lab _ hv
  have diff : x ≠ y := fun e => a.core.bi.flip a.edge (congrArg c.base e)
  by_cases nx : v = x
  · subst v
    have my : Outer s x y y := .inr (.inl (.inl rfl))
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ my a.edge.symm
    exact (a.ends a.ly (lab _ hw) my (sub _ hw) e).elim
      (fun b => diff b.1.symm) (fun b => ne b.2)
  by_cases ny : v = y
  · subst v
    have mx : Outer s x y x := .inl (.inl rfl)
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ mx a.edge
    exact (a.ends a.lx (lab _ hw) mx (sub _ hw) e).elim
      (fun b => ne b.2) (fun b => diff b.1)
  have child : ∃ z, Outer s x y z ∧ Pending s z ∧ s.parent z = v := by
    rcases OuterHit.where_exit (sub _ hv) lv with h|h
    · obtain ⟨z,m,p,e⟩ := h.resolve_left nx
      exact ⟨z,.inr (.inr ⟨.inl m,p⟩),p,e⟩
    · obtain ⟨z,m,p,e⟩ := h.resolve_left ny
      exact ⟨z,.inr (.inr ⟨.inr m,p⟩),p,e⟩
  obtain ⟨z,m,p,par⟩ := child
  have edge := a.entry.edge _ p
  rw [par] at edge
  obtain ⟨w,hw,dw,e⟩ := closed _ hv _ m edge
  have le : c.rank s (s.parent z) ≤ c.rank s w := a.core.ord.so1 _ _ p.1 (lab _ hw) e
  rw [par] at le
  exact dw (a.core.ord.unique _ _ (lab _ hw) lv (le_antisymm (greatest w hw) le))

end UMP.HI.Config
