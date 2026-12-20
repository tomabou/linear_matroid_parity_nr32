import UMP.HIDirtyTrace

/-! # Exits on one arm cannot be adjacent, even in the presence of blossoms -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

/-- A vertex from which the arm enters a fresh block, or its endpoint. -/
def ExitAt (s : State V F) (x u : V) :=
  u = x ∨ ∃ z ∈ s.path x, Pending s z ∧ s.parent z = u

def Outer (s : State V F) (x y u : V) :=
  ExitAt s x u ∨ ExitAt s y u ∨ (zone s x y u ∧ Pending s u)

namespace OuterHit
variable (a : c.OuterHit s k x y)
include a

theorem seen (l : s.labeled v = true) (e : ExitAt s v u) :
    s.labeled u = true ∧ u ∈ s.path v := by
  rcases e with rfl|⟨z,m,p,rfl⟩
  · exact ⟨l,a.forest.walks.last l⟩
  · exact ⟨a.core.ord.pred _ p.1,(a.forest.parent_mem a.entry l m p.2).1⟩

theorem descends (l : s.labeled v = true) (m : z ∈ s.path v) (p : Pending s z) :
    s.known v = true ∧ c.rank s (s.parent z) ≤ c.floorRank s v ∧
    s.block (s.parent z) ≠ s.block v := by
  have name := a.forest.tracked.names.waiting _ p.2
  have nd := a.forest.simple v l
  have walk := a.forest.walks.path v l
  obtain ⟨pre,last⟩ := a.forest.walks.ends v l
  obtain ⟨tail,eq⟩ := a.entry.path v l z p m
  refine ⟨?_,?_,?_⟩
  · rw [last] at nd walk m
    cases pre with
    | nil => rw [List.mem_singleton.mp m] at p; exact Bool.noConfusion (l.symm.trans p.2)
    | cons b pre =>
      exact a.orig.tail a.core walk.chain nd _ (List.mem_append_right _ List.mem_cons_self)
  · have lt := a.order.path a.core a.forest a.orig l m
    simpa only [floorRank,name] using lt
  · intro eqb
    have pl : s.labeled (s.parent z) = true := a.core.ord.pred _ p.1
    have miss : z ∉ s.path (s.parent z) := by
      rw [eq] at nd
      exact fun mem => (List.nodup_append.mp nd).2.2 _ mem _ List.mem_cons_self rfl
    have has := ((a.forest.walks.path _ pl).closed (a.forest.walks.last pl)).1
    have diff : s.block (s.parent z) ≠ s.block z := by
      intro e
      rw [e,name] at has
      contradiction
    rw [eq] at nd walk
    have vm := a.forest.walks.last l
    rw [eq] at vm
    have later : v ∈ tail := by
      by_contra no
      have ne : v ≠ z := by rintro rfl; exact Bool.noConfusion (l.symm.trans p.2)
      have lastmem : v ∈ s.path (s.parent z) :=
        (List.mem_append.mp vm).resolve_right (by simp [no,ne])
      have vv := a.forest.simple v l
      rw [last] at vv
      have free : v ∉ pre := fun h => (List.nodup_append.mp vv).2.2 _ h _ List.mem_cons_self rfl
      rcases List.append_eq_append_iff.mp (last.symm.trans eq) with ⟨t,e,h⟩|⟨t,e,h⟩
      · cases t with
        | nil => exact ne (List.cons.inj h).1
        | cons => simp at h
      · exact free (e.symm ▸ List.mem_append_left _ lastmem)
    have out := walk.noReturn nd later (by rw [← eqb]; exact Ne.symm diff)
    rw [← eqb] at out
    exact out (List.mem_append_left _ has)

theorem forbidden (l : s.labeled v = true) (m : z ∈ s.path v) (p : Pending s z) :
    ¬ Adj s.A (s.parent z) v := by
  intro e
  obtain ⟨old,le,diff⟩ := a.descends l m p
  have eq : s.parent v = s.parent z := a.core.ord.unique _ _ (a.core.ord.pred _ old)
    (a.core.ord.pred _ p.1)
    (le_antisymm (a.core.ord.so1 _ _ old (a.core.ord.pred _ p.1) e.symm)
      (le.trans (a.order.parent v)))
  have sep : c.model.separate s v (s.parent v) = true := by rw [eq]; exact bne_iff_ne.mpr diff.symm
  rw [← eq] at e
  exact a.core.ord.entry _ old (a.core.ord.so2 _ old sep e.symm) sep l

theorem same_arm (l : s.labeled z = true) (eu : ExitAt s z u) (ev : ExitAt s z v) :
    ¬ Adj s.A u v := by
  intro e
  have ne := fun h : u = v => a.core.bi.flip e (congrArg c.base h)
  rcases eu with rfl|⟨p,m,h,rfl⟩ <;> rcases ev with rfl|⟨q,n,b,rfl⟩
  · exact ne rfl
  · exact a.forbidden l n b e.symm
  · exact a.forbidden l m h e
  obtain ⟨_,ep⟩ := a.entry.path _ l _ h m
  obtain ⟨_,eq⟩ := a.entry.path _ l _ b n
  rcases List.append_eq_append_iff.mp (ep.symm.trans eq) with ⟨t,f,g⟩|⟨t,f,g⟩
  · cases t with
    | nil => exact ne (congrArg s.parent (List.cons.inj g).1)
    | cons =>
      refine a.forbidden (v := s.parent q) (a.core.ord.pred _ b.1) ?_ h e
      rw [f]
      exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.cons.inj g).1))
  · cases t with
    | nil => exact ne (congrArg s.parent (List.cons.inj g).1.symm)
    | cons =>
      refine a.forbidden (v := s.parent p) (a.core.ord.pred _ h.1) ?_ b e.symm
      rw [f]
      exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.cons.inj g).1))

end OuterHit
end UMP.HI.Config
