import UMP.HIPivotSearchOrder

/-!
# Search order across Grow

The lower scan cursor gives the first-contact bound for either end
of an unseen line. We use the fact that any labeled partner of such
a line has an active slot (tips and retirees are confined). The
immediate pivot case makes no SO2 assumption on the new line.
-/

namespace UMP.HI.Model

variable {V F S : Type} [Field F] {A : V → V → F} {m : Model S V} {s t : S}
  {o n : Tree V} {x y u : V} {new : V → Prop} {d : Step2 V} {base : V → Bool}

/-- Data of the old table. A line outside all current blocks can
only meet labeled vertices represented in VL. -/
structure Frontier (m : Model S V) (s : S) (o : Tree V) (A : V → V → F)
    (new : V → Prop) : Prop where
  fresh : ∀ x, new x → m.unseen s x = true ∧ ∃ b, m.input b = some x
  active : ∀ x y, new x → o.labeled y → Adj A x y → ∃ q a, m.vl s q a = some y
  order : ∀ p i x q j y, m.vl s p i = some x → m.vl s q j = some y →
    (p < q ∨ p = q ∧ i ≤ j) → o.rank x ≤ o.rank y

/-- Vertex v in Algorithm 5 is called u here. -/
theorem Frontier.first {P : S → Prop} {k i j : ℕ}
    (f : m.Frontier s o A new) (r : m.Slots s t A new)
    (scan : m.Growing P k i j s) (slot : m.vl s k i = some u) (nx : new x)
    (ly : o.labeled y) (edge : Adj A x y) : o.rank u ≤ o.rank y := by
  obtain ⟨un,b,ib⟩ := f.fresh _ nx
  obtain ⟨q,a,vy⟩ := f.active _ _ nx ly edge
  have curs := scan.free q a b ⟨y,x,vy,ib,un,(r.old _ _).mpr edge.symm⟩
  exact f.order _ _ _ _ _ _ slot vy (by omega)

/-- Mechanical order updates common to both cases. -/
structure GrowRank (o n : Tree V) (new : V → Prop) (u : V) : Prop where
  root : o.labeled u
  first : ∀ x, new x → ¬o.known x ∧ ¬o.labeled x
  upper : ∀ x, o.known x → n.upper x = o.upper x
  parent : ∀ x, o.known x → n.parent x = o.parent x
  keep : ∀ x y, o.labeled x → o.labeled y → o.rank x ≤ o.rank y → n.rank x ≤ n.rank y

/-- Plain Grow: the old matrix stays, the mate contact is absent
by the result of the algorithm's test. -/
theorem Ordered.plain_grow (ord : m.Ordered s A o) (gr : GrowRank o n new u)
    (first : ∀ x y, new x → o.labeled y → Adj A x y → o.rank u ≤ o.rank y)
    (known : ∀ x, n.known x → o.known x ∨ new x)
    (parent : ∀ x, new x → n.parent x = u)
    (mate : ∀ x, new x → n.upper x ≠ x → ¬ Adj A x u)
    (last : ∀ y, n.labeled y → ¬o.labeled y → ∀ x, o.labeled x → n.rank x ≤ n.rank y)
    (apart : ∀ x y, m.separate t x y = true → m.separate s x y = true) :
    (∀ x y, n.known x → n.labeled y → Adj A x y → n.rank (n.parent x) ≤ n.rank y) ∧
    (∀ x, n.known x → m.separate t x (n.parent x) = true →
      Adj A x (n.parent x) → n.upper x = x) := by
  constructor
  · intro x y kx ly edge
    rcases known x kx with k | nx
    · rw [gr.parent _ k]
      by_cases old : o.labeled y
      · exact gr.keep _ _ (ord.pred _ k) old (ord.so1 x y k old edge)
      · exact last _ ly old _ (ord.pred _ k)
    · rw [parent _ nx]
      by_cases old : o.labeled y
      · exact gr.keep _ _ gr.root old (first x y nx old edge)
      · exact last _ ly old _ gr.root
  · intro x kx sep edge
    rcases known x kx with k | nx
    · rw [gr.parent _ k] at sep edge
      rw [gr.upper _ k]
      exact ord.so2 _ k (apart _ _ sep) edge
    · rw [parent _ nx] at edge
      exact Classical.byContradiction fun ne => mate x nx ne edge

/-- The original line is the entire old part of the new block.
In the immediate case the lower endpoint is appended after the tip. -/
structure Immediate (m : Model S V) (t : S) (d : Step2 V) (o n : Tree V)
    (new : V → Prop) : Prop extends GrowRank o n new d.c where
  mask : ∀ x, d.old x → (d.inside x = true ↔ new x)
  old : ∀ x, o.labeled x ∨ o.known x → d.old x
  known : ∀ x, n.known x → (d.old x ∧ (o.known x ∨ new x)) ∨ x = d.bud ∨ x = d.tip
  redirect : ∀ x, new x → n.parent x = d.tip
  together : ∀ x, new x → m.separate t x d.tip = false
  bud : n.upper d.bud = d.bud
  bp : n.parent d.bud = d.c
  tp : n.parent d.tip = d.c
  after : n.rank d.c ≤ n.rank d.tip
  next : ∀ y, o.labeled y → o.rank d.c < o.rank y → n.rank d.tip ≤ n.rank y
  append : ∀ y, n.labeled y → ¬o.labeled y → y ≠ d.tip →
    n.rank d.tip ≤ n.rank y ∧ ∀ z, o.labeled z → n.rank z ≤ n.rank y

variable [DecidableEq V]

theorem Immediate.stable (h : m.Immediate t d o n new) (kx : o.known x) (ly : o.labeled y)
    (e : Adj (d.after A) x y) : Adj A x y := by
  have hx := h.old x (.inr kx)
  have hy := h.old y (.inl ly)
  by_contra bad
  rcases Step2.added hx hy e bad with a | a
  · exact (h.first _ ((h.mask x hx).mp a.1)).1 kx
  · exact (h.first _ ((h.mask y hy).mp a.1)).2 ly

theorem Immediate.bound (h : m.Immediate t d o n new) (v : d.Valid base A)
    (ord : m.Ordered s A o)
    (first : ∀ x y, new x → o.labeled y → Adj A x y → o.rank d.c ≤ o.rank y)
    (hx : d.old x) (nx : new x) (ly : o.labeled y) (e : Adj (d.after A) x y) :
    n.rank d.tip ≤ n.rank y := by
  have hy := h.old y (.inl ly)
  have lo : o.rank d.c ≤ o.rank y := by
    by_cases old : Adj A x y
    · exact first x y nx ly old
    rcases Step2.added hx hy e old with a | a
    · exact first d.g y ((h.mask _ v.old_g).mp v.gone) ly a.2.2.2
    · exact ((h.first _ ((h.mask y hy).mp a.1)).2 ly).elim
  apply h.next _ ly
  refine lt_of_le_of_ne lo ?_
  intro eq
  have ey := ord.unique _ _ h.root ly eq
  exact v.noPred hx ((h.mask _ hx).mpr nx) (ey.symm ▸ e.symm)

/-- HI Lemma 4.18 Case 1 after the immediate pivot. -/
theorem Immediate.so1 (h : m.Immediate t d o n new) (v : d.Valid base A)
    (ord : m.Ordered s A o)
    (first : ∀ x y, new x → o.labeled y → Adj A x y → o.rank d.c ≤ o.rank y)
    (kx : n.known x) (ly : n.labeled y) (e : Adj (d.after A) x y) :
    n.rank (n.parent x) ≤ n.rank y := by
  by_cases old : o.labeled y
  · have hy := h.old y (.inl old)
    rcases h.known _ kx with ⟨hx,k|nx⟩ | rfl | rfl
    · rw [h.parent _ k]
      exact h.keep _ _ (ord.pred _ k) old (ord.so1 _ _ k old (h.stable k old e))
    · rw [h.redirect _ nx]
      exact h.bound v ord first hx nx old e
    · rw [h.bp]
      exact h.keep _ _ h.root old
        (first _ _ ((h.mask _ v.old_g).mp v.gone) old ((v.bud hy).mp e).2)
    · have ny := (h.mask _ hy).mp ((v.tip hy).mp e).1
      exact ((h.first _ ny).2 old).elim
  by_cases tip : y = d.tip
  · subst y
    rcases h.known _ kx with ⟨hx,k|nx⟩ | rfl | rfl
    · have nx := (h.mask _ hx).mp ((v.tip hx).mp e.symm).1
      exact ((h.first _ nx).1 k).elim
    · rw [h.redirect _ nx]
    · rw [h.bp]
      exact h.after
    · rw [h.tp]
      exact h.after
  obtain ⟨ltip,lold⟩ := h.append _ ly old tip
  rcases h.known _ kx with ⟨_,k|nx⟩ | rfl | rfl
  · rw [h.parent _ k]
    exact lold _ (ord.pred _ k)
  · rw [h.redirect _ nx]
    exact ltip
  · rw [h.bp]
    exact lold _ h.root
  · rw [h.tp]
    exact lold _ h.root

theorem Immediate.so2 (h : m.Immediate t d o n new) (v : d.Valid base A)
    (ord : m.Ordered s A o)
    (apart : ∀ x y, m.separate t x y = true → m.separate s x y = true)
    (kx : n.known x) (sep : m.separate t x (n.parent x) = true)
    (edge : Adj (d.after A) x (n.parent x)) : n.upper x = x := by
  rcases h.known _ kx with ⟨_,k|nx⟩ | rfl | rfl
  · rw [h.parent _ k] at sep edge
    rw [h.upper _ k]
    exact ord.so2 _ k (apart _ _ sep) (h.stable k (ord.pred _ k) edge)
  · rw [h.redirect _ nx,h.together _ nx] at sep
    contradiction
  · exact h.bud
  · rw [h.tp] at edge
    exact (v.no_tip v.pred edge).elim

end UMP.HI.Model
