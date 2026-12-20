import UMP.HIStockPaths
import UMP.HIConstructQuiet

/-!
# Local table invariants of the executable HI updates

Keep every stored path inside the known or labeled vertices, including
paths of vertices without labels. This stronger assertion also covers
the unconditionally computed suffix reversals and pivot splices.
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {a b : List V} {x y u : V}

def Visible (s : State V F) (a : List V) :=
  ∀ z ∈ a, s.known z = true ∨ s.labeled z = true

theorem Visible.add (p : Visible s a) (q : Visible s b) : Visible s (a ++ b) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (p z) (q z)

theorem Visible.keep (p : Visible s a)
    (known : ∀ z, s.known z = true → t.known z = true)
    (lab : ∀ z, s.labeled z = true → t.labeled z = true) : Visible t a :=
  fun z hz => (p z hz).imp (known z) (lab z)

theorem visible_pair (hx : s.known x = true) (hy : s.known y = true) :
    Visible s [x,y] := by
  intro z hz
  simp at hz
  rcases hz with rfl|rfl <;> exact .inl (by assumption)

structure Maintained (s : State V F) : Prop where
  fixed : ∀ z, s.known z = false → s.block z = z
  budget : Bounded s
  paths : ∀ z, Visible s (s.path z)

variable [DecidableEq V] {c : Config V} {k : ℕ} {d : Step2 V} {f : Fork V}

theorem Maintained.start (c : Config V) (A : V → V → F) : Maintained (c.start A) := by
  refine ⟨fun _ _ => rfl,(simple_start c A).bounded,?_⟩
  intro z w hw
  by_cases h : z ∈ c.roots
  · simp [Config.start,h] at hw
    exact .inr (by simp [Config.start,hw,h])
  · simp [Config.start,h] at hw

theorem Maintained.prepare (h : Maintained s) : Maintained (c.prepare s u y) := by
  refine ⟨?_,h.budget,fun z => (h.paths z).keep ?_ (fun _ h => h)⟩
  · intro z hz
    simp only [Config.prepare,Bool.or_eq_false_iff] at hz
    simp [Config.prepare,hz.2,h.fixed _ hz.1]
  · intro w hw
    simp [Config.prepare,hw]

theorem Maintained.lower (h : Maintained s) (p : Visible s a)
    (hy : s.known y = true) (hm : s.known (c.mate y) = true) (fresh : Option V) :
    Maintained (c.lower s a y fresh) := by
  refine ⟨h.fixed,?_,?_⟩
  · intro z hz
    simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz ⊢
    split
    · split <;> omega
    · split
      · next h => rw [ite_eq_left h.2]; omega
      · have old := h.budget z (by tauto)
        omega
  · intro z
    have vis : Visible s ((c.lower s a y fresh).path z) := by
      simp only [Config.lower]
      split
      · exact p.add (visible_pair hy hm)
      split
      · exact p.add (visible_pair hm hy)
      · exact h.paths z
    exact vis.keep (fun _ h => h) (by intro w hw; simp [Config.lower,hw])

theorem Visible.upper (p : Visible s a) (q : Visible s b) (hx : s.labeled x = true) :
    Visible s (Path.upper a b x) := by
  apply Visible.add (p.add _)
  · intro z hz
    exact .inr (by
      rw [List.mem_singleton.mp hz]; exact hx)
  · intro z hz
    exact q _ (tail_sub (x := x) (List.mem_reverse.mp hz))

theorem Maintained.install (h : Maintained s) {xs : List V} {ret : Option (V × V)} :
    Maintained (s.install c xs (s.armsPath f x y) ret) := by
  let t := s.install c xs (s.armsPath f x y) ret
  have prior : ∀ z, Visible t (s.path z) :=
    fun z => (h.paths z).keep (fun _ h => h) (by intro w hw; simp [t,State.install,hw])
  refine ⟨h.fixed,?_,?_⟩
  · intro z hz
    simp only [State.install,Bool.or_eq_true,List.contains_iff_mem] at hz ⊢
    split
    · next e => exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr e) _
    · have old := h.budget z (by tauto)
      omega
  · intro z
    change Visible t (if z ∈ xs then s.armsPath f x y z else s.path z)
    split
    · next m =>
      have lab : t.labeled z = true := by simp [t,State.install,m]
      unfold State.armsPath
      split
      · exact (prior _).upper (prior _) lab
      · exact (prior _).upper (prior _) lab
    · exact prior z

variable [Field F]

theorem Maintained.pivot (h : Maintained s) (hc : s.labeled d.c = true) :
    Maintained (s.pivot d) := by
  let t := s.pivot d
  have prior : ∀ z, Visible t (s.path z) :=
    fun z => (h.paths z).keep (by intro w hw; simp [t,State.pivot,hw])
      (by intro w hw; simp [t,State.pivot,hw])
  have line : Visible t [d.bud,d.tip] :=
    visible_pair (by simp [t,State.pivot]) (by simp [t,State.pivot])
  refine ⟨?_,?_,?_⟩
  · intro z hz
    apply h.fixed
    simp [State.pivot] at hz
    tauto
  · intro z hz
    have lim := h.budget _ hc
    simp only [State.pivot,State.shift,Bool.or_eq_true,beq_iff_eq] at hz ⊢
    split
    · omega
    · have old := h.budget z (by tauto)
      split <;> omega
  · intro z
    change Visible t (s.liftPath d z)
    unfold State.liftPath
    split
    · exact (prior _).add line
    split
    · exact ((prior _).add line).add (fun _ hz => prior z _ (tail_sub hz))
    · exact prior z

variable [Fintype V]

omit [Field F] in
theorem Maintained.join (h : Maintained s) {mask : V → Bool} {bud tip : V}
    (known : ∀ z, mask z = true → s.known z = true) :
    Maintained (s.join k mask bud tip) := by
  refine ⟨?_,h.budget,h.paths⟩
  intro z hz
  have no : mask z ≠ true := by intro e; exact Bool.noConfusion (hz.symm.trans (known z e))
  simp [State.join,no,h.fixed _ hz]

end UMP.HI.Config
