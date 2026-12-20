import UMP.HIConstructQuiet

/-!
# How searchable positions are acquired and released

The initial pool contains exactly the input names and the roots.
Discovering a line marks its two original names. An insertion only
adds the new bud. It may release g because g receives a label in
that same operation, and the new tip also receives a label. Keeping
track of both inclusions gives the availability and freshness
requirements of the rectangular test count.
-/

namespace UMP.HI.Config

variable {V F : Type} {c : Config V} {s t : State V F} {k : ℕ} {x y u : V}
  {f : Fork V} {d : Step2 V}

structure Inventory (c : Config V) (s : State V F) : Prop where
  ready : ∀ x, x ∈ c.input ∨ s.known x = true → s.labeled x = false → x ∈ s.pool
  source : ∀ x ∈ s.pool, x ∈ c.roots ∨ x ∈ c.input ∨ s.known x = true

theorem Inventory.pool (a : c.Inventory s) : PendingPool s :=
  fun x h => a.ready x (.inr h)

theorem Inventory.stock [Field F] (a : c.Inventory s) (sp : c.Space s)
    (off : ∀ i b, c.reserve i b ∉ c.roots ∧ c.reserve i b ∉ c.input) : c.Stock s := by
  refine ⟨fun x hx _ => a.ready x (.inl hx),?_⟩
  intro b used
  obtain ⟨r,i⟩ := off s.used b
  have k := ((a.source _ used).resolve_left r).resolve_left i
  exact Bool.noConfusion ((sp.free b).symm.trans k)

/-- Extra labels require no additional positions. -/
theorem Inventory.label (a : c.Inventory s) (same : t.pool = s.pool) (known : t.known = s.known)
    (kept : ∀ x, s.labeled x = true → t.labeled x = true) : c.Inventory t := by
  constructor
  · intro x h l
    rw [same]
    rw [known] at h
    exact a.ready x h (Bool.eq_false_iff.mpr fun old =>
      Bool.noConfusion (l.symm.trans (kept x old)))
  · intro x h
    rw [same] at h
    rw [known]
    exact a.source x h

variable [DecidableEq V]

theorem Inventory.start (c : Config V) (A : V → V → F) :
    c.Inventory (c.start A) := by
  constructor
  · intro x h _
    simp [Config.start] at h ⊢
    exact .inr h
  · intro x h
    simpa [Config.start] using h

theorem Inventory.prepare (a : c.Inventory s)
    (hy : y ∈ c.input) (hz : c.mate y ∈ c.input) :
    c.Inventory (c.prepare s u y) := by
  constructor
  · intro x h l
    apply a.ready x _ l
    simp [Config.prepare,pair] at h
    rcases h with inp|known|rfl|rfl
    · exact .inl inp
    · exact .inr known
    · exact .inl hy
    · exact .inl hz
  · intro x h
    rcases a.source x h with r|inp|known
    · exact .inl r
    · exact .inr (.inl inp)
    · exact .inr (.inr (by simp [Config.prepare,known]))

/-- The transfer only uses the visible effects of a pivot and the
two labels. It works for the immediate and ordinary branches. -/
theorem Inventory.transfer (a : c.Inventory s) (same : t.pool = d.swap s.pool)
    (marked : ∀ x, t.known x = (s.known x || x == d.bud || x == d.tip))
    (kept : ∀ x, s.labeled x = true → t.labeled x = true)
    (gone : t.labeled d.g = true) (tip : t.labeled d.tip = true) :
    c.Inventory t := by
  constructor
  · intro x h l
    rw [same]
    by_cases b : x = d.bud
    · exact Finset.mem_insert.mpr (.inl b)
    have ng : x ≠ d.g := fun eq => Bool.noConfusion (l.symm.trans (eq.symm ▸ gone))
    have nt : x ≠ d.tip := fun eq => Bool.noConfusion (l.symm.trans (eq.symm ▸ tip))
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ng,a.ready x ?_ ?_⟩)
    · simpa [marked,b,nt] using h
    · exact Bool.eq_false_iff.mpr fun old => Bool.noConfusion (l.symm.trans (kept x old))
  · intro x hx
    rw [same] at hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · exact .inr (.inr (by simp [marked]))
    rcases a.source x (Finset.mem_erase.mp old).2 with r|inp|known
    · exact .inl r
    · exact .inr (.inl inp)
    · exact .inr (.inr (by simp [marked,known]))

variable [Field F] [Fintype V]

theorem Inventory.discover (a : c.Inventory s)
    (hy : y ∈ c.input) (hz : c.mate y ∈ c.input) (flag : Bool) :
    c.Inventory (c.discover s k u y flag) := by
  have p := a.prepare (u := u) hy hz
  cases flag
  · refine p.label rfl rfl ?_
    intro x h
    simp [Config.discover,lower,h]
  · let d := c.make s u y (c.pair y)
    apply p.transfer (d := d) rfl (fun _ => rfl)
    · intro x h
      simp [Config.discover,instant,State.join,lower,State.pivot,h]
    · simp [Config.discover,instant,State.join,lower,d,make]
    · simp [Config.discover,instant,State.join,lower,d,State.pivot]

theorem Inventory.insertArm (a : c.Inventory s) (mem : d.g ∈ f.high) :
    c.Inventory (c.insertArm s k x y f d) := by
  apply a.transfer (d := d) rfl (fun _ => rfl)
  · intro z old
    simp [Config.insertArm,State.join,State.install,State.pivot,old]
  · let w := s.pivot d
    change (w.labeled d.g || (w.batch c f).contains d.g) = true
    by_cases lab : w.labeled d.g = true
    · simp [lab]
    rw [Bool.or_eq_true_iff,List.contains_iff_mem,State.batch_mem]
    exact .inr ⟨List.mem_append_left _ mem,Bool.eq_false_iff.mpr lab⟩
  · simp [Config.insertArm,State.join,State.install,State.pivot]

theorem Inventory.merge (a : c.Inventory s) : c.Inventory (c.merge s k x y) := by
  unfold Config.merge
  split
  · exact a
  · split
    · split
      · exact a
      · next g first => exact a.insertArm (List.mem_of_mem_head? first)
    · refine a.label rfl rfl ?_
      intro z l
      simp [reuse,State.join,State.install,l]

end UMP.HI.Config
