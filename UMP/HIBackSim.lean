import UMP.HICacheScan

/-! # Using terminal information to verify a forward replacement

Q can assert that the ordinary journal is a suffix of the terminal
journal. P records the data representation at the *current* step.
The initial state and program contain no final journal. The proof
transports Q backwards only along executed callbacks, stopping at a hit.
-/

namespace UMP.HI.Reverse.Stripe.Replacement
open Meter Meter.Augmented Model

variable {S V W : Type} {m : Model S V} {d : Replacement m W}
    {P : S × W → Prop} {Q : S → Prop}

/-- The forward obligations may use the fact that the ordinary
post-state is covered by the terminal certificate. -/
structure Backward (d : Replacement m W) (P : S × W → Prop) (Q : S → Prop) : Prop where
  growPrev : ∀ s k x y flag, Q (m.discover s k x y flag) → Q s
  joinPrev : ∀ s k x y, Q (m.merge s k x y) → Q s
  grow : ∀ z, P z → ∀ k x y flag, Q (m.discover z.1 k x y flag) →
    (d.grow z k x y flag).1 = m.discover z.1 k x y flag ∧ P (d.grow z k x y flag)
  join : ∀ z, P z → ∀ k x y, Q (m.merge z.1 k x y) →
    (d.join z k x y).1 = m.merge z.1 k x y ∧ P (d.join z k x y)

/-- The backward implication requires no invariant on the extra state. -/
def Certified (P : S × W → Prop) (Q : S → Prop) (z : S × W)
    (x : Scored (S × W) V) (y : Scored S V) : Prop :=
  Q y.1.state → Q z.1 ∧ (P z → Good P x y)

def Rel (P : S × W → Prop) (Q : S → Prop)
    (f : S × W → Scored (S × W) V) (g : S → Scored S V) : Prop :=
  ∀ z, Certified P Q z (f z) (g z.1)

namespace Certified

theorem idle (z : S × W) (a : ℕ) :
    Certified (V := V) P Q z (.done z,a) (.done z.1,a) :=
  fun q => ⟨q,fun p => ⟨rfl,p⟩⟩

theorem next {z : S × W} {x : Scored (S × W) V} {y : Scored S V}
    {f : S × W → Scored (S × W) V} {g : S → Scored S V}
    (one : Certified P Q z x y) (two : Rel P Q f g) :
    Certified P Q z (seq x f) (seq y g) := by
  intro post
  have mid : Q y.1.state := by
    rcases y with ⟨r,c⟩
    cases r with
    | hit => exact post
    | done s => exact (two (s,z.2) post).1
  obtain ⟨earlier,simulate⟩ := one mid
  refine ⟨earlier,fun p => ?_⟩
  rcases x with ⟨r,c⟩
  obtain ⟨rfl,inv⟩ := simulate p
  cases r with
  | hit => exact ⟨rfl,inv⟩
  | done s =>
    obtain ⟨eq,ok⟩ := (two s post).2 inv
    simp only [seq,erasure,forget]
    rw [← eq]
    exact ⟨rfl,ok⟩

end Certified

variable {f : ℕ → S × W → Scored (S × W) V} {g : ℕ → S → Scored S V}

theorem rel_full (law : ∀ i, Rel P Q (f i) (g i)) (n : ℕ) :
    Rel P Q (full f n) (full g n) := by
  induction n with
  | zero => exact fun z => Certified.idle z 0
  | succ n ih => exact fun z => (ih z).next (law n)

theorem rel_short (lim : S → ℕ) (law : ∀ i, Rel P Q (f i) (g i)) (n i : ℕ) :
    Rel P Q (short (fun z => lim z.1) f n i) (short lim g n i) := by
  induction n generalizing i with
  | zero => exact fun z => Certified.idle z 0
  | succ n ih =>
    intro z
    rw [short,short]
    split
    · exact (law i z).next (ih (i+1))
    · exact Certified.idle z 0

namespace Backward

theorem lower (h : d.Backward P Q) (k i j : ℕ) :
    Rel P Q (single (d.attach.growOne k i j)) (single (m.growOne k i j)) := by
  intro z
  unfold single growOne
  dsimp [attach]
  cases m.vl z.1 k i with
  | none => exact Certified.idle z 1
  | some x =>
    cases m.input j with
    | none => exact Certified.idle z 1
    | some y =>
      change Certified P Q z (if m.unseen z.1 y && m.edge z.1 x y then
        .done (d.grow z k x y (m.edge z.1 x (m.mate y))) else .done z,1) _
      by_cases e : (m.unseen z.1 y && m.edge z.1 x y) = true
      · simp only [ite_eq_left e]
        intro post
        refine ⟨h.growPrev _ k x y (m.edge z.1 x (m.mate y)) post,fun p => ?_⟩
        obtain ⟨eq,ok⟩ := h.grow z p k x y (m.edge z.1 x (m.mate y)) post
        exact ⟨by simp only [erasure,forget,eq],ok⟩
      · simp only [ite_eq_right e]
        exact Certified.idle z 1

theorem upper (h : d.Backward P Q) (k a i j : ℕ) :
    Rel P Q (single (d.attach.inspectOne k a i j)) (single (m.inspectOne k a i j)) := by
  intro z
  unfold single inspectOne
  dsimp [attach]
  cases m.vl z.1 a i with
  | none => exact Certified.idle z 1
  | some x =>
    cases m.vl z.1 (2*k+1-a) j with
    | none => exact Certified.idle z 1
    | some y =>
      change Certified P Q z (if m.edge z.1 x y && m.separate z.1 x y then
        if m.sameRoot z.1 x y then .done (d.join z k x y) else .hit z k x y
        else .done z,1) _
      by_cases e : (m.edge z.1 x y && m.separate z.1 x y) = true
      · by_cases eq : m.sameRoot z.1 x y = true
        · simp only [ite_eq_left e,ite_eq_left eq]
          intro post
          refine ⟨h.joinPrev _ k x y post,fun p => ?_⟩
          obtain ⟨yes,ok⟩ := h.join z p k x y post
          exact ⟨by simp only [erasure,forget,yes],ok⟩
        · simp only [ite_eq_left e,ite_eq_right eq]
          exact fun q => ⟨q,fun p => ⟨rfl,p⟩⟩
      · simp only [ite_eq_right e]
        exact Certified.idle z 1

theorem rounds_rel (h : d.Backward P Q) (b : Span m) (p : Span.Prefix m) (k : ℕ) :
    Rel P Q ((d.window b).countRounds (d.plan p) k) (b.countRounds p k) := by
  have lo (u : ℕ) :
      Rel P Q ((d.window b).countLower (d.plan p) u) (b.countLower p u) := by
    apply rel_short (fun s => b.limit s u)
    intro i
    exact rel_short (fun _ => p.size u) (h.lower u i) _ _
  have bucket (u a : ℕ) :
      Rel P Q ((d.window b).countBucket u a) (b.countBucket u a) := by
    apply rel_short (fun s => b.limit s a)
    intro i
    exact rel_short (fun s => b.limit s (2*u+1-a)) (h.upper u a i) _ _
  apply rel_full
  intro j z
  exact (lo j z).next (rel_full (fun i => bucket j (j+1+i)) _)

theorem rounds (h : d.Backward P Q) (b : Span m) (p : Span.Prefix m) (k : ℕ)
    (z : S × W) (start : P z) (post : Q (b.countRounds p k z.1).1.state) :
    Good P ((d.window b).countRounds (d.plan p) k z) (b.countRounds p k z.1) :=
  (h.rounds_rel b p k z post).2 start

end Backward
end UMP.HI.Reverse.Stripe.Replacement
