import UMP.HISearchRules

/-!
# The path to a pending block name

In any labeled path containing a pending vertex, the entire prefix
before that vertex is the stored path of its parent.
-/

namespace UMP.HI.Config
variable {V F : Type} {s t w : State V F} {c : Config V}
  {p q a b : List V} {x y z : V} {f : Fork V}

def Via (s : State V F) (p : List V) :=
  ∀ z, Pending s z → z ∈ p → ∃ l, p = s.path (s.parent z) ++ z :: l

structure Entry (s : State V F) [Field F] : Prop where
  edge : ∀ z, Pending s z → Adj s.A z (s.parent z)
  path : ∀ x, s.labeled x = true → Via s (s.path x)

theorem Via.append (h : Via s p) (lab : ∀ v ∈ q, s.labeled v = true) :
    Via s (p ++ q) := by
  intro z hz mem
  have hp := (List.mem_append.mp mem).resolve_right
    (fun m => Bool.noConfusion (hz.2.symm.trans (lab z m)))
  obtain ⟨l,e⟩ := h z hz hp
  exact ⟨l ++ q,by rw [e,List.append_assoc,List.cons_append]⟩

theorem Via.keep (h : Via s p) (keep : ∀ z, Pending t z → z ∈ p →
    Pending s z ∧ t.path (t.parent z) = s.path (s.parent z)) : Via t p := by
  intro z hz mem
  obtain ⟨old,e⟩ := keep z hz mem
  rw [e]
  exact h z old mem

variable [DecidableEq V]

theorem Via.upper (h : Via s p) (lab : ∀ v ∈ suffix q z, s.labeled v = true)
    (endpt : s.labeled z = true) : Via s (Path.upper p q z) := by
  change Via s (p ++ (suffix q z).reverse ++ [z])
  exact (h.append (fun _ m => lab _ (List.mem_reverse.mp m))).append
    (fun _ m => (List.mem_singleton.mp m).symm ▸ endpt)

theorem Via.install (prev : ∀ z, w.labeled z = true → Via t (w.path z))
    (lx : w.labeled x = true) (ly : w.labeled y = true)
    (arms : ∀ z ∈ f.arms, t.labeled z = true)
    (lab : ∀ z, t.labeled z = (w.labeled z || (w.batch c f).contains z))
    (out : ∀ z, t.path z = if z ∈ w.batch c f then w.armsPath f x y z else w.path z)
    (sub : ∀ z ∈ w.batch c f, suffix (w.path (chosen f x y z)) z ⊆ f.arms) :
    ∀ z, t.labeled z = true → Via t (t.path z) := by
  intro z hz
  rw [out]
  split
  · next m =>
    have tail := sub z m
    have l := arms z (State.batch_mem.mp m).1
    unfold State.armsPath
    split
    · next h =>
      simp only [chosen,h,ite_true] at tail
      exact (prev y ly).upper (fun _ mem => arms _ (tail mem)) l
    · next h =>
      simp only [chosen,ite_eq_right h] at tail
      exact (prev x lx).upper (fun _ mem => arms _ (tail mem)) l
  · next h =>
    rw [lab,Bool.or_eq_true,List.contains_iff_mem] at hz
    exact prev z (hz.resolve_right h)

variable [Field F]

theorem Entry.start (c : Config V) (A : V → V → F) : Entry (c.start A) :=
  ⟨fun _ h => by have := h.1; contradiction,
   fun _ _ _ h => by have := h.1; contradiction⟩

variable [Fintype V] [DecidableEq F] {k : ℕ}

theorem Entry.reuse (a : Entry s) (core : c.Core s)
    (fork : s.fork x y = some f) (p : SimplePaths s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) :
    Entry (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have old (z : V) (h : Pending t z) : Pending s z :=
    ⟨h.1,(Bool.or_eq_false_iff.mp h.2).1⟩
  have prev (v : V) (l : s.labeled v = true) : Via t (s.path v) := by
    apply (a.path v l).keep
    intro z hz _
    have prior := old z hz
    have lab : s.labeled (s.parent z) = true := core.ord.pred _ prior.1
    refine ⟨prior,?_⟩
    change (if s.parent z ∈ s.batch c f then _ else _) = _
    rw [ite_eq_right (by simp [State.batch_mem,lab])]
    rfl
  exact ⟨fun z hz => a.edge z (old _ hz),
    Via.install (c := c) (f := f) prev lx ly (fun _ h => installed h)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ h => old_tail fork (p _ lx) (p _ ly) (State.batch_mem.mp h).1)⟩

end UMP.HI.Config
