import UMP.HIUnseen

/-! # Positions, active slots and labeled parents of the concrete state -/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {c : Config V} {d : Step2 V}
  {x y u : V} {k : ℕ}

def DistinctPos (s : State V F) :=
  ∀ x y, s.labeled x = true → s.labeled y = true → s.pos x = s.pos y → x = y

structure Locations (c : Config V) (s : State V F) : Prop where
  pos : DistinctPos s
  slots : ∀ p z, z ∈ s.vl.bucket p → s.labeled z = true ∧ c.height s z = p
  parent : ∀ z, s.known z = true → s.labeled (s.parent z) = true

theorem DistinctPos.rank (a : DistinctPos s) (limit : Bounded s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (eq : c.rank s x = c.rank s y) :
    x = y := by
  have xy := (rank_le (limit _ lx).le (limit _ ly).le).mp eq.le
  have yx := (rank_le (limit _ ly).le (limit _ lx).le).mp eq.ge
  exact a _ _ lx ly (by omega)

variable [DecidableEq V]

theorem Locations.start (c : Config V) (A : V → V → F) : c.Locations (c.start A) := by
  constructor
  · intro x y lx _ e
    have h : x ∈ c.roots := by simpa [Config.start] using lx
    exact (List.idxOf_inj h).mp e
  · intro p z h
    by_cases e : p = 0
    · subst p
      have hz : z ∈ c.roots := by simpa [Config.start,VL.init] using h
      exact ⟨by simp [Config.start,hz],root_height hz⟩
    · simp [Config.start,VL.init,e] at h
  · intro z hz
    contradiction

theorem Locations.prepare (a : c.Locations s) (lab : s.labeled u = true) :
    c.Locations (c.prepare s u y) := by
  refine ⟨a.pos,a.slots,?_⟩
  intro z hz
  change (s.known z || c.pair y z) = true at hz
  change s.labeled (if c.pair y z then u else s.parent z) = true
  split
  · exact lab
  · next ne => exact a.parent _ ((Bool.or_eq_true_iff.mp hz).resolve_right ne)

theorem DistinctPos.lower (a : DistinctPos s) (bound : Bounded s)
    (p : List V) (opt : Option V) : DistinctPos (c.lower s p y opt) := by
  intro x z lx lz eq
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at lx lz eq
  split at eq <;> split at eq
  all_goals
    first | split at eq | skip
  all_goals
    first | split at eq | skip
  all_goals
    have bx := bound x
    have bz := bound z
    first | omega | exact a x z (by tauto) (by tauto) eq | grind

theorem Locations.lower (a : c.Locations s) (bound : Bounded s)
    (off : s.labeled y = false ∧ s.labeled (c.mate y) = false)
    (p : List V) (opt : Option V) : c.Locations (c.lower s p y opt) := by
  refine ⟨a.pos.lower bound _ _,?_,?_⟩
  · intro i v m
    rcases VL.mem_push.mp m with old|⟨new,lev⟩
    · obtain ⟨l,h⟩ := a.slots _ _ old
      have ne : v ≠ y := fun e => Bool.noConfusion (l.symm.trans (e.symm ▸ off.1))
      have nm : v ≠ c.mate y := fun e => Bool.noConfusion (l.symm.trans (e.symm ▸ off.2))
      simpa [Config.lower,height,l,ne,nm] using h
    · rw [List.mem_singleton.mp new]
      exact ⟨by simp [Config.lower],(List.mem_singleton.mp new) ▸ lev⟩
  · intro z hz
    simp [Config.lower,a.parent z hz]

theorem Locations.install (a : c.Locations s) (bound : Bounded s) (f : Fork V)
    (paths : V → List V) (ret : Option (V × V)) :
    c.Locations (s.install c (s.batch c f) paths ret) := by
  constructor
  · intro x y lx ly eq
    simp only [State.install,Bool.or_eq_true,List.contains_iff_mem] at lx ly eq
    split at eq
    · next hx =>
      split at eq
      · exact (List.idxOf_inj hx).mp (Nat.add_left_cancel eq)
      · next hy => have := bound _ (ly.resolve_right hy); omega
    · next hx =>
      have := bound _ (lx.resolve_right hx)
      split at eq
      · omega
      · next hy => exact a.pos _ _ (lx.resolve_right hx) (ly.resolve_right hy) eq
  · intro i z m
    rcases VL.mem_push.mp m with old|⟨new,lev⟩
    · obtain ⟨l,h⟩ := a.slots _ _ old
      simpa [State.install,height,l,State.old_batch (c := c) (f := f) l] using h
    · have mem := (List.mem_filter.mp new).1
      simp [State.install,height,mem,lev]
  · intro z h
    change s.known z = true at h
    simp [State.install,a.parent z h]

variable [Field F]

theorem Locations.pivot (a : c.Locations s) (sp : c.Splice s d) :
    c.Locations (s.pivot d) := by
  constructor
  · intro x y lx ly eq
    simp only [State.pivot,State.shift,Bool.or_eq_true,beq_iff_eq] at lx ly eq
    by_cases b : x = d.tip
    · by_cases e : y = d.tip
      · exact b.trans e.symm
      simp only [ite_eq_left b,ite_eq_right e] at eq
      split at eq <;> omega
    by_cases e : y = d.tip
    · simp only [ite_eq_right b,ite_eq_left e] at eq
      split at eq <;> omega
    simp only [ite_eq_right b,ite_eq_right e] at eq
    apply a.pos _ _ (lx.resolve_right b) (ly.resolve_right e)
    split at eq <;> split at eq <;> omega
  · intro i z h
    obtain ⟨l,lev⟩ := a.slots _ _ h
    exact ⟨by simp [State.pivot,l],(sp.stable z l).trans lev⟩
  · intro z h
    change (s.known z || z == d.bud || z == d.tip) = true at h
    change (s.labeled (s.redirect d z) || s.redirect d z == d.tip) = true
    unfold State.redirect
    split
    · simp [sp.anchor]
    · next ne =>
      have prior : s.known z = true := by simp at h; tauto
      split <;> simp [a.parent z prior]

end UMP.HI.Config
