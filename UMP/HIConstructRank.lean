import UMP.HIConstructRun
import UMP.HIRead
import UMP.HIReadOrder

/-!
# Concrete insertion of the tip in the search order

Use positions for the order inside one level. A growing radix leaves
all prior order comparisons intact. HI Corollary 4.9 is used only as
the prefix equality in Splice, before the actual path operation.
-/

namespace UMP.HI

namespace State

variable {V F : Type} [DecidableEq V] {s : State V F} {c : Config V} {f : Fork V}
  {x : V} {xs : List V} {paths : V → List V} {ret : Option (V × V)}

theorem batch_mem :
    x ∈ s.batch c f ↔ x ∈ f.arms ∧ s.labeled x = false := by
  simp [batch]

theorem batch_nodup : (s.batch c f).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

theorem batch_live : (s.live (s.batch c f)).Nodup := batch_nodup.filter _

theorem old_batch (hx : s.labeled x = true) : x ∉ s.batch c f := by simp [batch_mem,hx]

theorem install_old (hx : x ∉ xs) :
    (s.install c xs paths ret).path x = s.path x ∧
    (s.install c xs paths ret).pos x = s.pos x := by simp [install,hx]

theorem install_new (hx : x ∈ xs) :
    (s.install c xs paths ret).path x = paths x ∧
    (s.install c xs paths ret).labeled x = true ∧
    (s.install c xs paths ret).pos x = s.bound + xs.idxOf x := by simp [install,hx]

end State

namespace Config

variable {V F : Type}


theorem digit {a b i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    a * (m+1) + i ≤ b * (m+1) + j ↔ a < b ∨ a = b ∧ i ≤ j := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right (m+1) h
    rw [Nat.succ_mul] at this
    omega
  · subst b
    omega
  · have := Nat.mul_le_mul_right (m+1) h
    rw [Nat.succ_mul] at this
    omega

variable {c : Config V} {s t : State V F} {x y : V} {d : Step2 V}

theorem rank_le (a : s.pos x ≤ s.bound) (b : s.pos y ≤ s.bound) :
    c.rank s x ≤ c.rank s y ↔
      c.height s x < c.height s y ∨ c.height s x = c.height s y ∧ s.pos x ≤ s.pos y :=
  digit a b

def Bounded (s : State V F) := ∀ x, s.labeled x = true → s.pos x < s.bound

theorem Bounded.monotone (r : Bounded s) (hx : s.labeled x = true)
    (hy : s.labeled y = true) (le : c.rank s x ≤ c.rank s y) : c.height s x ≤ c.height s y := by
  have := (rank_le (r _ hx).le (r _ hy).le).mp le
  omega

/-- Data on the old paths, including the exact split used by Step 3. -/
structure Splice [DecidableEq V] (c : Config V) (s : State V F) (d : Step2 V) : Prop where
  budget : Bounded s
  anchor : s.labeled d.c = true
  fresh : ∀ x, s.labeled x = true → d.old x
  bud : c.real d.bud = false
  tip : c.real d.tip = false
  meet : ∀ x, s.labeled x = true → (s.path x).any d.inside = true →
    s.path x = s.path d.c ++ suffix (s.path x) d.c

variable [DecidableEq V] [Field F]

theorem Splice.stable (a : c.Splice s d) (x : V) (hx : s.labeled x = true) :
    c.height (s.pivot d) x = c.height s x := by
  simp only [height,State.pivot,State.liftPath,ite_eq_right (a.fresh x hx).2]
  split
  · next h =>
    have eq := congrArg (Path.mass c.real) (a.meet x hx h)
    rw [Path.mass_append] at eq
    have z : Path.mass c.real [d.bud,d.tip] = 0 := by simp [Path.mass,a.bud,a.tip]
    simp only [Path.level,Path.splice,Path.mass_append,z,add_zero,eq]
  · rfl

theorem Splice.level_tip (a : c.Splice s d) :
    c.height (s.pivot d) d.tip = c.height s d.c := by
  have z : Path.mass c.real [d.bud,d.tip] = 0 := by simp [Path.mass,a.bud,a.tip]
  simp [height,State.pivot,State.liftPath,Path.level,z]

/-- Later appends may change the positional bound. Old vertices and
the tip keep the heights and shifted positions of the pivot stage. -/
structure Extension (c : Config V) (s t : State V F) (d : Step2 V) : Prop extends c.Splice s d where
  bound : s.bound + 1 ≤ t.bound
  level : ∀ x, s.labeled x = true ∨ x = d.tip → c.height t x = c.height (s.pivot d) x
  pos : ∀ x, s.labeled x = true ∨ x = d.tip → t.pos x = s.shift d x

namespace Extension

variable (r : c.Extension s t d)
include r

theorem limit (hx : s.labeled x = true ∨ x = d.tip) : t.pos x ≤ t.bound := by
  rw [r.pos x hx]
  have b := r.bound
  have a := r.budget _ r.anchor
  rcases hx with hx | rfl
  · have w := r.budget _ hx
    unfold State.shift
    split_ifs <;> omega
  · simp [State.shift]
    omega

theorem prior (hx : s.labeled x = true) : c.height t x = c.height s x :=
  (r.level x (.inl hx)).trans (r.toSplice.stable x hx)

theorem keep (x y : V) (hx : s.labeled x = true) (hy : s.labeled y = true)
    (le : c.rank s x ≤ c.rank s y) : c.rank t x ≤ c.rank t y := by
  have old := (rank_le (r.budget x hx).le (r.budget y hy).le).mp le
  rw [rank_le (r.limit (.inl hx)) (r.limit (.inl hy)),r.prior hx,r.prior hy,
    r.pos x (.inl hx),r.pos y (.inl hy)]
  simp only [State.shift,ite_eq_right (r.fresh _ hx).2,ite_eq_right (r.fresh _ hy).2]
  split_ifs <;> omega

theorem after : c.rank t d.c ≤ c.rank t d.tip := by
  rw [rank_le (r.limit (.inl r.anchor)) (r.limit (.inr rfl)),r.prior r.anchor,
    r.level _ (.inr rfl),r.toSplice.level_tip,r.pos _ (.inr rfl),r.pos _ (.inl r.anchor)]
  simp [State.shift,(r.fresh _ r.anchor).2]

theorem next (y : V) (hy : s.labeled y = true) (lt : c.rank s d.c < c.rank s y) :
    c.rank t d.tip ≤ c.rank t y := by
  have old := mt (rank_le (c := c) (r.budget y hy).le (r.budget _ r.anchor).le).mpr
    (not_le_of_gt lt)
  rw [rank_le (r.limit (.inr rfl)) (r.limit (.inl hy)),r.prior hy,
    r.level _ (.inr rfl),r.toSplice.level_tip,r.pos _ (.inr rfl),r.pos _ (.inl hy)]
  simp only [State.shift,ite_true,ite_eq_right (r.fresh _ hy).2]
  split_ifs <;> omega

end Extension
end Config
end UMP.HI
