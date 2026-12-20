import UMP.HIStampStop

/-!
# Current dummy names and block membership

An allocated pair remains known, has two distinct non-real endpoints,
and is never reused. A new block registration stores the same tip and
bud at every vertex it takes in. This is an invariant of the actual
array updates rather than an assumption on the history of the search.
-/

namespace UMP.HI.Config
open Model Finset

variable {V F : Type} {s t : State V F} {c : Config V}
    {E : Finset (V × V)} {u y x : V}

structure Auxiliary (c : Config V) (s : State V F) : Prop where
  same : ∀ e ∈ s.dummy, s.block e.1 = s.block e.2
  known : ∀ e ∈ s.dummy, s.known e.1 = true ∧ s.known e.2 = true
  zero : ∀ e ∈ s.dummy, c.real e.2 = false
  unique : ∀ e ∈ s.dummy, e.1 ≠ e.2 ∧
    ∀ q ∈ s.dummy, q ≠ e → q.1 ≠ e.2 ∧ q.2 ≠ e.2
  stored : ∀ z, s.tip z ≠ s.bud z → (s.tip z,s.bud z) ∈ s.dummy

structure Roster (c : Config V) (E : Finset (V × V)) (s : State V F) : Prop where
  aux : c.Auxiliary s
  root : ∀ x ∈ c.roots, s.known x = false ∧ s.labeled x = true
  real : ∀ e ∈ E, s.known e.1 = true ∨ s.known e.2 = true → s.block e.1 = s.block e.2

theorem Roster.links (n : c.Roster E s) : c.Connected s E :=
  ⟨fun x h => (n.root x h).1,n.real,n.aux.same⟩

theorem Roster.start [DecidableEq V] (c : Config V) (A : V → V → F) (E : Finset (V × V)) :
    c.Roster E (c.start A) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> simp [Config.start]

theorem Auxiliary.copy (q : c.Auxiliary s) (same : t.dummy = s.dummy)
    (known : ∀ x, s.known x = true → t.known x = true)
    (block : ∀ x y, s.block x = s.block y → t.block x = t.block y)
    (names : ∀ z, t.tip z ≠ t.bud z → (t.tip z,t.bud z) ∈ s.dummy) :
    c.Auxiliary t := by
  constructor <;> rw [same]
  · exact fun e he => block _ _ (q.same _ he)
  · exact fun e he => ⟨known _ (q.known _ he).1,known _ (q.known _ he).2⟩
  · exact q.zero
  · exact q.unique
  · exact names

variable [DecidableEq V] [Fintype V] [Field F] {k : ℕ} {d : Step2 V}

theorem Auxiliary.pivot (q : c.Auxiliary s) (r : c.PivotData s t k d)
    (fresh : ∀ x, s.known x = true → d.old x)
    (ins : t.dummy = insert (d.tip,d.bud) s.dummy)
    (tip : t.known d.tip = true)
    (names : ∀ z, t.tip z = (if d.inside z then d.tip else s.tip z) ∧
      t.bud z = (if d.inside z then d.bud else s.bud z)) :
    c.Auxiliary t := by
  have old (p) (hp : p ∈ s.dummy) : d.old p.1 ∧ d.old p.2 :=
    ⟨fresh _ (q.known _ hp).1,fresh _ (q.known _ hp).2⟩
  constructor <;> rw [ins]
  · intro e he
    rcases mem_insert.mp he with rfl|a
    · exact (r.register.rewrite r.valid.t).trans (r.register.rewrite r.valid.b).symm
    · exact Classical.byContradiction fun n => r.register.apart n (q.same e a)
  · intro e he
    rcases mem_insert.mp he with rfl|a
    · exact ⟨tip,r.register.bud.1⟩
    · exact ⟨r.known _ (q.known _ a).1,r.known _ (q.known _ a).2⟩
  · intro e he
    rcases mem_insert.mp he with rfl|a
    · exact r.extension.bud
    · exact q.zero e a
  · intro e he
    rcases mem_insert.mp he with rfl|a
    · refine ⟨r.different,fun p hp ne => ?_⟩
      have h := old p ((mem_insert.mp hp).resolve_left ne)
      exact ⟨h.1.1,h.2.1⟩
    · refine ⟨(q.unique e a).1,?_⟩
      intro p hp ne
      rcases mem_insert.mp hp with rfl|h
      · exact ⟨(old e a).2.2.symm,(old e a).2.1.symm⟩
      · exact (q.unique e a).2 p h ne
  · intro z
    rw [(names z).1,(names z).2]
    split
    · exact fun _ => mem_insert_self _ _
    · exact fun n => mem_insert_of_mem (q.stored _ n)

omit [Field F] in
theorem Roster.joined {mask : V → Bool} {bud : V} (n : c.Roster E s) (aux : c.Auxiliary t)
    (r : s.Register t k mask bud)
    (known : ∀ z, c.real z = true ∨ s.labeled z = true → t.known z = s.known z)
    (p : c.Lines E) : c.Roster E t := by
  refine ⟨aux,?_,?_⟩
  · intro z hz
    obtain ⟨nk,l⟩ := n.root z hz
    exact ⟨(known z (.inr l)).trans nk,r.keep _ l⟩
  · intro e he h
    rw [known _ (.inl (p.flags e he).1),known _ (.inl (p.flags e he).2)] at h
    exact Classical.byContradiction fun ne => r.apart ne (n.real _ he h)

end UMP.HI.Config
