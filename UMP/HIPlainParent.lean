import UMP.HIPlainHit

/-! # Unique pending children and strict neighbor comparisons -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

variable {v w : V}

theorem PlainHit.last_mem (a : c.PlainHit s k x y) {v : V} (lv : s.labeled v = true) :
    v ∈ s.path v := by
  obtain ⟨_,e⟩ := a.forest.walks.ends _ lv
  rw [e]
  exact List.mem_append_right _ List.mem_cons_self

theorem PlainHit.parent (a : c.PlainHit s k x y) (m : zone s x y z)
    (l : s.labeled z = false) :
    Pending s z ∧ s.labeled (s.parent z) = true ∧ zone s x y (s.parent z) ∧
      s.parent z ≠ x ∧ s.parent z ≠ y := by
  have pend : Pending s z := by
    have vis := (a.forest.tracked.table.paths x).add (a.forest.tracked.table.paths y)
    exact ⟨(vis _ (List.mem_append.mpr m)).resolve_right (by simp [l]),l⟩
  refine ⟨pend,a.core.ord.pred _ pend.1,?_⟩
  rcases m with h|h
  · obtain ⟨mem,ne⟩ := a.forest.parent_mem a.entry a.lx h l
    exact ⟨.inl mem,ne,fun e => a.diff _ mem (e.symm ▸ a.last_mem a.ly)⟩
  · obtain ⟨mem,ne⟩ := a.forest.parent_mem a.entry a.ly h l
    exact ⟨.inr mem,fun e => a.diff _ (e.symm ▸ a.last_mem a.lx) mem,ne⟩

theorem PlainHit.injective (a : c.PlainHit s k x y) (mz : zone s x y z)
    (mw : zone s x y w) (pz : Pending s z) (pw : Pending s w)
    (eq : s.parent z = s.parent w) : z = w := by
  have same (v) (lv : s.labeled v = true) (hz : z ∈ s.path v) (hw : w ∈ s.path v) :
      z = w := by
    obtain ⟨_,e⟩ := a.entry.path _ lv _ pz hz
    obtain ⟨_,d⟩ := a.entry.path _ lv _ pw hw
    rw [eq] at e
    exact (List.cons.inj (List.append_cancel_left (e.symm.trans d))).1
  rcases mz with h|h <;> rcases mw with g|g
  · exact same _ a.lx h g
  · have m := (a.forest.parent_mem a.entry a.lx h pz.2).1
    rw [eq] at m
    exact (a.diff _ m (a.forest.parent_mem a.entry a.ly g pw.2).1).elim
  · have m := (a.forest.parent_mem a.entry a.ly h pz.2).1
    rw [eq] at m
    exact (a.diff _ (a.forest.parent_mem a.entry a.lx g pw.2).1 m).elim
  · exact same _ a.ly h g

theorem PlainHit.smaller (a : c.PlainHit s k x y) (mz : zone s x y z)
    (mw : zone s x y w) (lz : s.labeled z = false)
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

end UMP.HI.Config
