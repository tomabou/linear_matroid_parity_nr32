import UMP.HIRankRules

/-! # Position order within each active bucket -/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {c : Config V} {u y : V} {d : Step2 V}

def SlotOrder (s : State V F) :=
  ∀ p, (s.vl.bucket p).Pairwise (fun x y => s.pos x ≤ s.pos y)

variable [DecidableEq V]

theorem index_order {xs : List V} (nd : xs.Nodup) :
    xs.Pairwise (fun x y => xs.idxOf x ≤ xs.idxOf y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj le
  exact (List.get_idxOf nd ⟨i,hi⟩).trans_le
    (le.le.trans (List.get_idxOf nd ⟨j,hj⟩).symm.le)

theorem SlotOrder.start (nd : c.roots.Nodup) (A : V → V → F) : SlotOrder (c.start A) := by
  intro p
  by_cases h : p = 0
  · simpa [Config.start,VL.init,h] using index_order nd
  · simp [Config.start,VL.init,h]

theorem SlotOrder.install (a : SlotOrder s) (loc : c.Locations s) (bound : Bounded s)
    (f : Fork V) (paths : V → List V) (ret : Option (V × V)) :
    SlotOrder (s.install c (s.batch c f) paths ret) := by
  let xs := s.batch c f
  let t := s.install c xs paths ret
  intro p
  have prior (x : V) (hx : x ∈ s.vl.bucket p) : t.pos x = s.pos x ∧ s.pos x < s.bound :=
    ⟨(State.install_old (State.old_batch (loc.slots _ _ hx).1)).2,bound _ (loc.slots _ _ hx).1⟩
  have fresh (x : V) (hx : x ∈ xs) : t.pos x = s.bound + xs.idxOf x := (State.install_new hx).2.2
  have sorted : xs.Pairwise (fun x y => t.pos x ≤ t.pos y) := by
    apply (index_order (xs := xs) State.batch_nodup).imp_of_mem
    intro x y hx hy le
    rw [fresh _ hx,fresh _ hy]
    exact Nat.add_le_add_left le _
  apply List.pairwise_append.mpr
  refine ⟨?_,(sorted.filter _).filter _,?_⟩
  · apply (a p).imp_of_mem
    intro x y hx hy le
    exact (prior x hx).1.trans_le (le.trans (prior y hy).1.symm.le)
  · intro x hx y hy
    have mem : y ∈ xs := (List.mem_filter.mp (List.mem_filter.mp hy).1).1
    exact (prior x hx).1.trans_le ((prior x hx).2.le.trans
      ((Nat.le_add_right _ _).trans (fresh y mem).symm.le))

theorem SlotOrder.lower (a : SlotOrder s) (loc : c.Locations s) (bound : Bounded s)
    (off : s.labeled y = false ∧ s.labeled (c.mate y) = false)
    (p : List V) (opt : Option V) : SlotOrder (c.lower s p y opt) := by
  let t := c.lower s p y opt
  intro i
  have old (x : V) (hx : x ∈ s.vl.bucket i) : t.pos x = s.pos x := by
    have l := (loc.slots _ _ hx).1
    have ne : x ≠ y := by rintro rfl; simp [l] at off
    have nm : x ≠ c.mate y := by rintro rfl; simp [l] at off
    simp [t,Config.lower,ne,nm]
  apply List.pairwise_append.mpr
  refine ⟨?_,List.Pairwise.filter _ (List.pairwise_singleton _ _),?_⟩
  · apply (a i).imp_of_mem
    intro x z hx hz le
    exact (old x hx).trans_le (le.trans (old z hz).symm.le)
  · intro x hx z hz
    have e : z = c.mate y := List.mem_singleton.mp (List.mem_filter.mp hz).1
    change t.pos x ≤ t.pos z
    rw [old x hx,e]
    simpa [t,Config.lower] using (bound _ (loc.slots _ _ hx).1).le

variable [Field F]

theorem SlotOrder.pivot (a : SlotOrder s) (loc : c.Locations s) (sp : c.Splice s d) :
    SlotOrder (s.pivot d) := by
  intro p
  apply (a p).imp_of_mem
  intro x y hx hy le
  simp only [State.pivot,State.shift,ite_eq_right (sp.fresh x (loc.slots _ _ hx).1).2,
    ite_eq_right (sp.fresh y (loc.slots _ _ hy).1).2]
  split_ifs <;> omega

end UMP.HI.Config
