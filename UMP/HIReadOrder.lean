import UMP.HIPivotGrow

/-!
# Search order when a new label precedes an old label at a higher level

Appending to an individual VL bucket need not put a vertex last in
the global order. For the old contacts, use an auxiliary comparison
which postpones newly labeled non-tip vertices. Restore the actual
rank by checking new labels against parents only. Those parents have
level at most k and the new labels have level at least k+1.
-/

namespace UMP.HI.Model

variable {V F S : Type} {m : Model S V} {s t : S}
  {o n : Tree V} {x y u : V} {new : V → Prop} {d : Step2 V} {base : V → Bool}

structure Step3Local [DecidableEq V] (d : Step2 V) (o n : Tree V) : Prop where
  known : ∀ x, n.known x → (d.old x ∧ o.known x) ∨ x = d.bud ∨ x = d.tip
  old : ∀ x, o.labeled x → d.old x
  upper : ∀ x, d.old x → o.known x → n.upper x = o.upper x
  bud : n.upper d.bud = d.bud
  first : n.parent d.bud = d.c
  second : n.parent d.tip = d.c
  redirect : ∀ x, d.old x → o.known x → n.parent x =
    if d.inside x = true ∧ o.parent x = d.c then d.tip else o.parent x
  keep : ∀ x y, o.labeled x → o.labeled y → o.rank x ≤ o.rank y → n.rank x ≤ n.rank y
  after : n.rank d.c ≤ n.rank d.tip
  next : ∀ y, o.labeled y → o.rank d.c < o.rank y → n.rank d.tip ≤ n.rank y

structure ImmediateLocal (m : Model S V) (t : S) (d : Step2 V) (o n : Tree V)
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

def Latest (o n : Tree V) (tip : V) :=
  ∀ y, n.labeled y → ¬o.labeled y → y ≠ tip →
    ∀ x, n.known x → n.rank (n.parent x) ≤ n.rank y

variable [Fintype V]

noncomputable def Tree.delay (o n : Tree V) (u : V) : Tree V := by
  classical
  exact {n with rank := fun x => if o.labeled x ∨ x = u then n.rank x else Finset.univ.sup n.rank}

theorem Tree.delay_eq (h : o.labeled x ∨ x = u) :
    (o.delay n u).rank x = n.rank x := by
  classical
  simp [Tree.delay,h]

theorem Tree.delay_le : n.rank x ≤ (o.delay n u).rank x := by
  classical
  simp only [Tree.delay]
  split
  · exact le_rfl
  · exact Finset.le_sup (f := n.rank) (Finset.mem_univ x)

theorem Tree.delay_append (o n : Tree V) (u : V) (y : V) (_ : n.labeled y)
    (fresh : ¬o.labeled y) (ne : y ≠ u) :
    (o.delay n u).rank u ≤ (o.delay n u).rank y ∧
      ∀ z, o.labeled z → (o.delay n u).rank z ≤ (o.delay n u).rank y := by
  classical
  have bound : ∀ z, (o.delay n u).rank z ≤ (o.delay n u).rank y := by
    intro z
    simp only [Tree.delay, fresh, ne, false_or, ite_false]
    split
    · exact Finset.le_sup (f := n.rank) (Finset.mem_univ z)
    · exact le_rfl
  exact ⟨bound u, fun z _ => bound z⟩

theorem Step3Local.delay [DecidableEq V] (h : Step3Local d o n) (l : o.labeled d.c) :
    Step3 d o (o.delay n d.tip) := by
  refine ⟨h.known,h.old,h.upper,h.bud,h.first,h.second,h.redirect,?_,?_,?_,
    o.delay_append n d.tip⟩
  · intro a b x y le
    rw [Tree.delay_eq (.inl x),Tree.delay_eq (.inl y)]
    exact h.keep a b x y le
  · rw [Tree.delay_eq (.inl l),Tree.delay_eq (.inr rfl)]
    exact h.after
  · intro z hz lt
    rw [Tree.delay_eq (.inr rfl),Tree.delay_eq (.inl hz)]
    exact h.next z hz lt

theorem GrowRank.delay (h : GrowRank o n new u) (z : V) : GrowRank o (o.delay n z) new u := by
  refine ⟨h.root,h.first,h.upper,h.parent,?_⟩
  intro a b x y le
  rw [Tree.delay_eq (.inl x),Tree.delay_eq (.inl y)]
  exact h.keep a b x y le

theorem ImmediateLocal.delay (h : m.ImmediateLocal t d o n new) :
    m.Immediate t d o (o.delay n d.tip) new := by
  refine ⟨h.toGrowRank.delay _,h.mask,h.old,h.known,h.redirect,h.together,h.bud,h.bp,h.tp,
    ?_,?_,o.delay_append n d.tip⟩
  · rw [Tree.delay_eq (.inl h.root),Tree.delay_eq (.inr rfl)]
    exact h.after
  · intro z hz lt
    rw [Tree.delay_eq (.inr rfl),Tree.delay_eq (.inl hz)]
    exact h.next z hz lt

theorem Latest.restore (latest : Latest o n u) (kx : n.known x) (ly : n.labeled y)
    (e : (o.delay n u).rank (n.parent x) ≤ (o.delay n u).rank y) :
    n.rank (n.parent x) ≤ n.rank y := by
  by_cases old : o.labeled y ∨ y = u
  · rw [Tree.delay_eq old] at e
    exact Tree.delay_le.trans e
  · exact latest _ ly (fun h => old (.inl h)) (fun h => old (.inr h)) _ kx

variable [Field F] {A : V → V → F}

theorem Ordered.grow_local (ord : m.Ordered s A o) (gr : GrowRank o n new u)
    (first : ∀ x y, new x → o.labeled y → Adj A x y → o.rank u ≤ o.rank y)
    (known : ∀ x, n.known x → o.known x ∨ new x)
    (parent : ∀ x, new x → n.parent x = u)
    (mate : ∀ x, new x → n.upper x ≠ x → ¬ Adj A x u)
    (last : Latest o n u)
    (apart : ∀ x y, m.separate t x y = true → m.separate s x y = true) :
    (∀ x y, n.known x → n.labeled y → Adj A x y → n.rank (n.parent x) ≤ n.rank y) ∧
    (∀ x, n.known x → m.separate t x (n.parent x) = true →
      Adj A x (n.parent x) → n.upper x = x) := by
  have spec := ord.plain_grow (gr.delay u) first known parent mate
    (fun y ly fresh => (o.delay_append n u y ly fresh (fun e => fresh (e ▸ gr.root))).2) apart
  exact ⟨fun x y k l e => last.restore k l (spec.1 x y k l e),spec.2⟩

variable [DecidableEq V]

theorem Step3Local.so1 (up : Step3Local d o n) (ord : m.Ordered s A o)
    (br : m.Branch s o d) (v : d.Valid base A) (last : Latest o n d.tip)
    (kx : n.known x) (ly : n.labeled y) (e : Adj (d.after A) x y) :
    n.rank (n.parent x) ≤ n.rank y :=
  last.restore kx ly (ord.step_so1 br v (up.delay br.root) kx ly e)

theorem Step3Local.so2 (up : Step3Local d o n) (ord : m.Ordered s A o)
    (br : m.Branch s o d) (v : d.Valid base A)
    (apart : ∀ a b, m.separate t a b = true → m.separate s a b = true)
    (kx : n.known x) (sep : m.separate t x (n.parent x) = true)
    (e : Adj (d.after A) x (n.parent x)) : n.upper x = x :=
  ord.step_so2 (n := o.delay n d.tip) br v (up.delay br.root) apart kx sep e

theorem ImmediateLocal.so1 (h : m.ImmediateLocal t d o n new) (v : d.Valid base A)
    (ord : m.Ordered s A o)
    (first : ∀ x y, new x → o.labeled y → Adj A x y → o.rank d.c ≤ o.rank y)
    (last : Latest o n d.tip) (kx : n.known x) (ly : n.labeled y) (e : Adj (d.after A) x y) :
    n.rank (n.parent x) ≤ n.rank y :=
  last.restore kx ly (h.delay.so1 v ord first kx ly e)

theorem ImmediateLocal.so2 (h : m.ImmediateLocal t d o n new) (v : d.Valid base A)
    (ord : m.Ordered s A o)
    (apart : ∀ x y, m.separate t x y = true → m.separate s x y = true)
    (kx : n.known x) (sep : m.separate t x (n.parent x) = true)
    (e : Adj (d.after A) x (n.parent x)) : n.upper x = x :=
  h.delay.so2 v ord apart kx sep e

end UMP.HI.Model
