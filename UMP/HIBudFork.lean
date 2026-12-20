import UMP.HIBudNames

/-!
# What is still required at a reused fork

The missing geometric condition concerns entry to the two strict arms.
No condition on the name, status or location of the common bud is
needed. The two last common vertices have labels by the exit property.
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {c : Config V} {x y z g : V}
  {k : ℕ} {f : Fork V} {d : Step2 V}

def Dormant (s : State V F) := ∀ x, s.labeled x = false → s.path x = []

/-- Only pending vertices on blocks strictly beyond the fork matter. -/
def ArmEntry (s : State V F) (f : Fork V) :=
  ∀ z, Pending s z → (∃ w ∈ f.arms, s.block z = s.block w) → z ∈ f.arms

variable [DecidableEq V]

theorem Dormant.start (c : Config V) (A : V → V → F) : Dormant (c.start A) := by
  intro z hz
  simp [Config.start] at hz
  simp [Config.start,hz]

omit [DecidableEq V] in
theorem Dormant.simple (h : Dormant s) (p : SimplePaths s) (z : V) :
    (s.path z).Nodup := by
  cases e : s.labeled z with
  | false => simp [h z e]
  | true => exact p _ e

theorem Dormant.install {xs : List V} {paths : V → List V} {ret : Option (V × V)}
    (h : Dormant s) : Dormant (s.install c xs paths ret) := by
  intro z hz
  simp [State.install] at hz
  simp [State.install,hz.2,h z hz.1]

theorem Dormant.lower {a : List V} {fresh : Option V} (h : Dormant s) :
    Dormant (c.lower s a y fresh) := by
  intro z hz
  simp [Config.lower] at hz
  simp [Config.lower,hz.1.2,h _ hz.1.1]
  tauto

theorem Exits.right (e : Exits s) (found : s.fork x y = some f) :
    s.labeled f.right = true := by
  obtain ⟨same,_,⟨a,b,h,away⟩,_⟩ := s.fork_spec found
  apply Bool.eq_true_of_not_eq_false
  intro un
  obtain ⟨w,hw,eq⟩ := e _ _ _ _ h un
  exact Bool.noConfusion ((away _ hw).symm.trans (beq_iff_eq.mpr (eq.trans same.symm)))

theorem fork_misses (found : s.fork x y = some f) (p : (s.path x).Nodup)
    (q : (s.path y).Nodup) (h : s.block z = s.block f.left) : z ∉ f.arms := by
  obtain ⟨same,⟨a,b,pa,miss⟩,⟨r,t,pr,avoid⟩,hi,lo⟩ := s.fork_spec found
  rw [pa] at p hi
  rw [pr] at q lo
  rw [suffix_of_simple p] at hi
  rw [suffix_of_simple q] at lo
  rw [Fork.arms,hi,lo]
  intro hz
  rcases List.mem_append.mp hz with hz|hz
  · have shared : s.meets z y = true := by
      refine List.any_eq_true.mpr ⟨f.right,?_,beq_iff_eq.mpr (h.trans same)⟩
      rw [pr]
      exact List.mem_append_right _ List.mem_cons_self
    exact Bool.noConfusion (shared.symm.trans (miss z hz))
  · exact Bool.noConfusion ((avoid z hz).symm.trans (beq_iff_eq.mpr h))

theorem BudNames.inherit_of_entry (h : BudNames s) (e : Exits s) (empty : Dormant s)
    (simple : SimplePaths s) (found : s.fork x y = some f) (diff : f.left ≠ f.right)
    (active : ActiveArm s f) (entry : ArmEntry s f) : Inherit s f := by
  obtain ⟨name,pend⟩ := h.two _ _ (e.last found) (e.right found) diff (s.fork_spec found).1
  have same := (h.waiting _ pend.2).trans name.symm
  refine ⟨diff,pend,same,name,fork_misses found (empty.simple simple _) (empty.simple simple _) same,?_⟩
  intro z hz ne un
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp hz
  have he : s.block z = s.block w := beq_iff_eq.mp eq
  rw [Fork.seeds,ite_eq_right diff,List.mem_cons] at hw
  rcases hw with rfl|mem
  · exact (ne ((h.waiting _ un).symm.trans (he.trans name))).elim
  · exact entry _ ⟨active _ hz,un⟩ ⟨_,mem,he⟩

variable [Field F]

theorem Dormant.pivot (h : Dormant s) : Dormant (s.pivot d) := by
  intro z hz
  simp [State.pivot] at hz
  simp [State.pivot,State.liftPath,hz.2,h z hz.1]

variable [Fintype V]

theorem Dormant.discover (h : Dormant s) (flag : Bool) :
    Dormant (c.discover s k x y flag) := by
  have a : Dormant (c.prepare s x y) := h
  cases flag
  · exact a.lower
  · exact a.pivot.lower

theorem Dormant.merge (h : Dormant s) : Dormant (c.merge s k x y) := by
  unfold Config.merge
  split
  · exact h
  · split
    · split
      · exact h
      · exact h.pivot.install (c := c) (ret := none)
    · exact h.install (c := c) (ret := none)

end UMP.HI.Config
