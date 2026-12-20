import UMP.HIRecordScan
import UMP.HIRoundMeter

/-! # Logging through the same measured HI scans

The augmented model reads the same VL slots, input prefix and
adjacency tests. Only discovery and merge can change the payload.
-/

namespace UMP.HI.Model
open Meter Meter.Augmented

variable {S V W : Type}

structure EventLog (m : Model S V) (W : Type) where
  grow : S → ℕ → V → V → Bool → W → W
  join : S → ℕ → V → V → W → W

namespace EventLog

variable {m : Model S V} (d : EventLog m W)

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
  discover z k x y flag := (m.discover z.1 k x y flag,d.grow z.1 k x y flag z.2)
  merge z k x y := (m.merge z.1 k x y,d.join z.1 k x y z.2)

def window (b : Span m) : Span d.attach where
  limit z := b.limit z.1
  vacant z := b.vacant z.1

def plan (p : Span.Prefix m) : Span.Prefix d.attach where
  size := p.size
  valid z := p.valid z.1

structure Stable (P : S × W → Prop) : Prop where
  grow : ∀ z, P z → ∀ k x y flag, P (d.attach.discover z k x y flag)
  join : ∀ z, P z → ∀ k x y, P (d.attach.merge z k x y)

variable {d} {P : S × W → Prop}

theorem Stable.lowerCell (h : d.Stable P) (k i j : ℕ) :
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
        .done (d.attach.discover z k x y (m.edge z.1 x (m.mate y))) else .done z,1) _
      by_cases e : (m.unseen z.1 y && m.edge z.1 x y) = true
      · simp only [ite_eq_left e]
        exact ⟨rfl,h.grow z hz k x y (m.edge z.1 x (m.mate y))⟩
      · simp only [ite_eq_right e]
        exact ⟨rfl,hz⟩

theorem Stable.upperCell (h : d.Stable P) (k a i j : ℕ) :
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
        if m.sameRoot z.1 x y then .done (d.attach.merge z k x y) else .hit z k x y
        else .done z,1) _
      by_cases e : (m.edge z.1 x y && m.separate z.1 x y) = true
      · by_cases eq : m.sameRoot z.1 x y = true
        · simp only [ite_eq_left e,ite_eq_left eq]
          exact ⟨rfl,h.join z hz k x y⟩
        · simp only [ite_eq_left e,ite_eq_right eq]
          exact ⟨rfl,hz⟩
      · simp only [ite_eq_right e]
        exact ⟨rfl,hz⟩

variable (b : Span m) (p : Span.Prefix m)

theorem Stable.lower (h : d.Stable P) (k : ℕ) :
    Sim P ((d.window b).countLower (d.plan p) k) (b.countLower p k) := by
  apply sim_short (fun s => b.limit s k)
  intro i
  exact sim_short (fun _ => p.size k) (h.lowerCell k i) _ _

theorem Stable.bucket (h : d.Stable P) (k a : ℕ) :
    Sim P ((d.window b).countBucket k a) (b.countBucket k a) := by
  apply sim_short (fun s => b.limit s a)
  intro i
  exact sim_short (fun s => b.limit s (2*k+1-a)) (h.upperCell k a i) _ _

theorem Stable.rounds (h : d.Stable P) (k : ℕ) :
    Sim P ((d.window b).countRounds (d.plan p) k) (b.countRounds p k) := by
  apply sim_full
  intro j z hz
  exact (h.lower b p j z hz).next (sim_full (fun i => h.bucket b j (j+1+i)) _)

end EventLog
end UMP.HI.Model
