import UMP.HIRecordModel

/-! # Substituting data-dependent implementations in a metered scan

A replacement may use the extra data to compute the new state. On
states satisfying its invariant it must return the very same ordinary
state as the original callback. Neither search order nor early-exit
accounting is changed. -/

namespace UMP.HI.Reverse.Stripe
open Meter Meter.Augmented Model
variable {S V W : Type} {m : Model S V}

structure Replacement (m : Model S V) (W : Type) where
  grow : S × W → ℕ → V → V → Bool → S × W
  join : S × W → ℕ → V → V → S × W

namespace Replacement
variable (d : Replacement m W)

def attach : Model (S × W) V where
  width := m.width
  inputs := m.inputs
  vl z := m.vl z.1
  input := m.input
  unseen z := m.unseen z.1
  edge z := m.edge z.1
  separate z := m.separate z.1
  sameRoot z := m.sameRoot z.1
  mate := m.mate
  discover := d.grow
  merge := d.join

def window (b : Span m) : Span d.attach where
  limit z := b.limit z.1
  vacant z := b.vacant z.1

def plan (p : Span.Prefix m) : Span.Prefix d.attach where
  size := p.size
  valid z := p.valid z.1

structure Preserves (P : S × W → Prop) : Prop where
  grow : ∀ z, P z → ∀ k x y flag,
    (d.grow z k x y flag).1 = m.discover z.1 k x y flag ∧ P (d.grow z k x y flag)
  join : ∀ z, P z → ∀ k x y, (d.join z k x y).1 = m.merge z.1 k x y ∧ P (d.join z k x y)

variable {d} {P : S × W → Prop}

theorem Preserves.lower (h : d.Preserves P) (k i j : ℕ) :
    Sim P (single (d.attach.growOne k i j)) (single (m.growOne k i j)) := by
  intro z hz
  unfold single growOne
  dsimp [attach]
  cases m.vl z.1 k i with
  | none => exact ⟨rfl,hz⟩
  | some x =>
    cases m.input j with
    | none => exact ⟨rfl,hz⟩
    | some y =>
      change Good P (if m.unseen z.1 y && m.edge z.1 x y then
        .done (d.grow z k x y (m.edge z.1 x (m.mate y))) else .done z,1) _
      by_cases e : (m.unseen z.1 y && m.edge z.1 x y) = true
      · simp only [ite_eq_left e]
        obtain ⟨eq,ok⟩ := h.grow z hz k x y (m.edge z.1 x (m.mate y))
        exact ⟨by simp only [erasure,forget,eq],ok⟩
      · simp only [ite_eq_right e]
        exact ⟨rfl,hz⟩

theorem Preserves.upper (h : d.Preserves P) (k a i j : ℕ) :
    Sim P (single (d.attach.inspectOne k a i j)) (single (m.inspectOne k a i j)) := by
  intro z hz
  unfold single inspectOne
  dsimp [attach]
  cases m.vl z.1 a i with
  | none => exact ⟨rfl,hz⟩
  | some x =>
    cases m.vl z.1 (2*k+1-a) j with
    | none => exact ⟨rfl,hz⟩
    | some y =>
      change Good P (if m.edge z.1 x y && m.separate z.1 x y then
        if m.sameRoot z.1 x y then .done (d.join z k x y) else .hit z k x y
        else .done z,1) _
      by_cases e : (m.edge z.1 x y && m.separate z.1 x y) = true
      · by_cases eq : m.sameRoot z.1 x y = true
        · simp only [ite_eq_left e,ite_eq_left eq]
          obtain ⟨yes,ok⟩ := h.join z hz k x y
          exact ⟨by simp only [erasure,forget,yes],ok⟩
        · simp only [ite_eq_left e,ite_eq_right eq]
          exact ⟨rfl,hz⟩
      · simp only [ite_eq_right e]
        exact ⟨rfl,hz⟩

theorem Preserves.rounds (h : d.Preserves P) (b : Span m) (p : Span.Prefix m) (k : ℕ) :
    Sim P ((d.window b).countRounds (d.plan p) k) (b.countRounds p k) := by
  have lower (u : ℕ) :
      Sim P ((d.window b).countLower (d.plan p) u) (b.countLower p u) := by
    apply sim_short (fun s => b.limit s u)
    intro i
    exact sim_short (fun _ => p.size u) (h.lower u i) _ _
  have bucket (u a : ℕ) :
      Sim P ((d.window b).countBucket u a) (b.countBucket u a) := by
    apply sim_short (fun s => b.limit s a)
    intro i
    exact sim_short (fun s => b.limit s (2*u+1-a)) (h.upper u a i) _ _
  apply sim_full
  intro j z hz
  exact (lower j z hz).next (sim_full (fun i => bucket j (j+1+i)) _)

end Replacement
end UMP.HI.Reverse.Stripe
