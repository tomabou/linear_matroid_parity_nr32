import UMP.HIReadSound

/-!
# Invariants of an actual lower label

The ordinary Grow operation updates the lower endpoint's path. The
partner remains pending at its exact discovered age. Registering this
original line at its upper endpoint coalesces no opposite-side names.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] {c : Config V} {s t : State V F}
  {k : ℕ} {u y z : V} {A : V → V → F}

structure Facts (c : Config V) (k : ℕ) (s : State V F) : Prop where
  support : c.OnInput s
  age : c.Age s k
  blocks : s.Blocks c.base
  active : s.Available

theorem Facts.next (a : c.Facts k s) : c.Facts (k+1) s :=
  ⟨a.support,a.age.next,a.blocks,a.active⟩

/-- For insertion-free updates, pending vertices are either untouched
or the still-open upper endpoint of the newly discovered line. -/
theorem Facts.same (a : c.Facts k s)
    (pred : ∀ x, s.known x = true → s.labeled (s.parent x) = true)
    (matrix : t.A = s.A)
    (stable : ∀ x, s.labeled x = true → c.height t x = c.height s x)
    (labels : ∀ x, s.labeled x = true → t.labeled x = true)
    (known : ∀ x, s.known x = true → t.known x = true)
    (source : ∀ x, Pending t x → s.known x = true ∧ t.parent x = s.parent x ∨
      c.height s (t.parent x) = k ∧ s.labeled (t.parent x) = true)
    (bl : t.Blocks c.base) (av : t.Available) : c.Facts k t := by
  refine ⟨?_,?_,bl,av⟩
  · intro x y e
    rw [matrix] at e
    exact (a.support _ _ e).imp (labels _) (Or.imp (known _) id)
  · intro x pending
    rcases source x pending with ⟨kx,px⟩|⟨level,l⟩
    · have old : s.labeled x = false := Bool.eq_false_iff.mpr (fun yes =>
        Bool.noConfusion ((labels x yes).symm.trans pending.2))
      rw [px,stable _ (pred x kx)]
      exact a.age _ ⟨kx,old⟩
    · rw [stable _ l,level]

variable [DecidableEq V]

theorem pair_names : c.pair y z = true ↔ z = y ∨ z = c.mate y := by simp [pair]

structure FreshLine (c : Config V) (s : State V F) (y : V) : Prop where
  unmarked : ∀ x, c.pair y x = true → s.known x = false ∧ s.labeled x = false
  singleton : ∀ x, c.pair y x = true → ∀ z, s.block z = x ↔ z = x
  side : c.base y = c.base (c.mate y)

namespace FreshLine

variable (h : c.FreshLine s y)
include h

omit [Field F] in
theorem own {x : V} (hx : c.pair y x = true) : s.block x = x :=
  (h.singleton x hx x).mpr rfl

omit [Field F] in
theorem uniform {x z : V} (eq : s.block x = s.block z) : c.pair y x = c.pair y z := by
  cases a : c.pair y x <;> cases b : c.pair y z
  · rfl
  · have e := (h.singleton _ b _).mp (eq.trans (h.own b))
    exact a.symm.trans (e.symm ▸ b)
  · have e := (h.singleton _ a _).mp (eq.symm.trans (h.own a))
    exact ((b.symm.trans (e.symm ▸ a))).symm
  · rfl

omit [Field F] in
theorem preserve (u : V) (x z : V) (eq : s.block x = s.block z) :
    (c.prepare s u y).block x = (c.prepare s u y).block z := by
  simp only [prepare,h.uniform eq,eq]

omit [Field F] in
theorem opposite (u x z : V) (ne : c.base x ≠ c.base z)
    (eq : (c.prepare s u y).block x = (c.prepare s u y).block z) : s.block x = s.block z := by
  have unpack : ∀ a, (c.prepare s u y).block a = y → c.pair y a = true := by
    intro a h₁
    simp only [prepare] at h₁
    split at h₁
    · assumption
    · have aeq := (h.singleton _ (pair_names.mpr (.inl rfl)) _).mp h₁
      exact pair_names.mpr (.inl aeq)
  by_cases hit : (c.prepare s u y).block x = y
  · have side : ∀ a, c.pair y a = true → c.base a = c.base y := by
      intro a ha
      rcases pair_names.mp ha with rfl | rfl
      · rfl
      · exact h.side.symm
    exact (ne ((side x (unpack _ hit)).trans (side z (unpack _ (eq.symm.trans hit))).symm)).elim
  · have ax : ¬c.pair y x = true := fun h₁ => hit (by simp [prepare,h₁])
    have az : ¬c.pair y z = true := fun h₁ => hit (eq.trans (by simp [prepare,h₁]))
    simpa [prepare,ax,az] using eq

omit [Field F] in
theorem untouched {x : V} (l : s.labeled x = true) : x ≠ c.mate y := by
  intro eq
  exact Bool.noConfusion (l.symm.trans (h.unmarked _ (pair_names.mpr (.inr eq))).2)

variable [Fintype V] [DecidableEq F]

theorem plain (u : V) (a : c.Facts k s)
    (ord : c.model.Ordered s s.A (c.tree s))
    (label : s.labeled u = true) (level : c.height s u = k) :
    let t := c.lower (c.prepare s u y) (s.path u) y none
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
  let t := c.lower (c.prepare s u y) (s.path u) y none
  have stable : ∀ x, s.labeled x = true → c.height t x = c.height s x := by
    intro x hx
    simp [t,height,lower,prepare,h.untouched hx]
  have labels : ∀ x, s.labeled x = true → t.labeled x = true := by
    intro x hx
    simp [t,lower,prepare,hx]
  have known : ∀ x, s.known x = true → t.known x = true := by
    intro x hx
    simp [t,lower,prepare,hx]
  constructor
  · refine a.same ord.pred rfl stable labels known ?_
      (a.blocks.same rfl (h.preserve u) (h.opposite u) labels ?_)
      (a.active.same rfl (fun _ x => State.Listed.push rfl x) (h.preserve u) ?_)
    · intro x px
      change Pending t x at px
      by_cases p : c.pair y x = true
      · right
        simpa [t,lower,prepare,p] using And.intro level label
      · have old : s.known x = true := by simpa [t,lower,prepare,p] using px.1
        exact .inl ⟨old,by simp [lower,prepare,p]⟩
    · intro x px
      have ne : x ≠ c.mate y := fun eq =>
        Bool.noConfusion (px.1.symm.trans (h.unmarked _ (pair_names.mpr (.inr eq))).1)
      exact ⟨known _ px.1,by simp [lower,prepare,px.2,ne]⟩
    · intro x hx miss
      change t.labeled x = true at hx
      have e : x = c.mate y := by simpa [t,lower,prepare,miss] using hx
      subst x
      exact ⟨_,VL.mem_push.mpr (.inr ⟨List.mem_singleton_self _,rfl⟩)⟩
  · exact .grow (c.tree t) stable

end FreshLine
end UMP.HI.Config
