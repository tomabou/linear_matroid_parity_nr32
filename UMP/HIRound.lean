import UMP.FrozenHI

/-!
# An ordered scheduler for the synchronized HI search

A slot number is permanent once populated. Fresh inserts in a bucket
become visible to later iterations *in the same nested scan*. We read
the current state on every visit. Empty and retired slots are skipped.
The state type can hold the fundamental table, paths and block structure.
The two state updates (discovery, including immediate merger, and ordinary
merger) are parameters. No operation for deciding absence is supplied.

Reference: Hamada and Iwata, arXiv:2610.03030, Algorithms 2–5.
-/

namespace UMP.HI

variable {S V : Type}

/-- A positive encounter retains the precise state and the two endpoints.
This interface does not assume the path concatenation is a legal gain. -/
inductive Result (S V : Type) where
  | done (s : S)
  | hit (s : S) (k : ℕ) (u v : V)

def Result.next (r : Result S V) (f : S → Result S V) : Result S V :=
  match r with
  | .done s => f s
  | .hit s k u v => .hit s k u v

/-- Bounded ascending scan with immediate return on a hit. -/
def sweep (f : ℕ → S → Result S V) : ℕ → S → Result S V
  | 0, s => .done s
  | n+1, s => (sweep f n s).next (f n)

/-- Inactive entries of VL have value none. The lower scan ranges over
the original endpoints only. Every newly created auxiliary line has
already been discovered. -/
structure Model (S V : Type) where
  width : ℕ
  inputs : ℕ
  vl : S → ℕ → ℕ → Option V
  input : ℕ → Option V
  unseen : S → V → Bool
  edge : S → V → V → Bool
  separate : S → V → V → Bool
  sameRoot : S → V → V → Bool
  mate : V → V
  /-- The final flag requests the immediate merger of Algorithm 5. -/
  discover : S → ℕ → V → V → Bool → S
  merge : S → ℕ → V → V → S

namespace Model

variable (m : Model S V)

/-- An unprocessed contact of a labeled vertex with an unseen input. -/
def Free (s : S) (p i j : ℕ) :=
  ∃ u v, m.vl s p i = some u ∧ m.input j = some v ∧
    m.unseen s v = true ∧ m.edge s u v = true

/-- Every active cross-block edge is read with the higher level first. -/
def Edge (s : S) (p i q j : ℕ) :=
  q ≤ p ∧ ∃ u v, m.vl s p i = some u ∧ m.vl s q j = some v ∧
    m.edge s u v = true ∧ m.separate s u v = true

def growOne (k i j : ℕ) (s : S) : Result S V :=
  match m.vl s k i, m.input j with
  | some u, some v =>
    if m.unseen s v && m.edge s u v then
      .done (m.discover s k u v (m.edge s u (m.mate v)))
    else .done s
  | _, _ => .done s

def inspectOne (k h i j : ℕ) (s : S) : Result S V :=
  match m.vl s h i, m.vl s (2*k+1-h) j with
  | some u, some v =>
    if m.edge s u v && m.separate s u v then
      if m.sameRoot s u v then .done (m.merge s k u v)
      else .hit s k u v
    else .done s
  | _, _ => .done s

def lower (k : ℕ) :=
  sweep (fun i => sweep (m.growOne k i) m.inputs) m.width

def upperBucket (k h : ℕ) :=
  sweep (fun i => sweep (m.inspectOne k h i) m.width) m.width

def upper (k : ℕ) :=
  sweep (fun a => m.upperBucket k (k+1+a)) (k+1)

def round (k : ℕ) (s : S) := (m.lower k s).next (m.upper k)

def rounds (k : ℕ) := sweep m.round k

/-- Pause between Grow and AssignUpperLevel in round k. -/
def freeze (k : ℕ) (s : S) := (m.rounds k s).next (m.lower k)

end Model

/-- A dependent postcondition supports both normal and early exits. -/
def Ensures (Q : S → Prop) (H : S → ℕ → V → V → Prop) : Result S V → Prop
  | .done s => Q s
  | .hit s k u v => H s k u v

variable {Q R : S → Prop} {H : S → ℕ → V → V → Prop} {z : Result S V}

theorem Ensures.next (hz : Ensures Q H z) {g : S → Result S V}
    (step : ∀ t, Q t → Ensures R H (g t)) : Ensures R H (z.next g) := by
  cases z with
  | done s => exact step s hz
  | hit => exact hz

theorem sweep_spec {f : ℕ → S → Result S V} (I : ℕ → S → Prop)
    (n : ℕ) (s : S) (start : I 0 s)
    (step : ∀ j < n, ∀ t, I j t → Ensures (I (j+1)) H (f j t)) :
    Ensures (I n) H (sweep f n s) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [sweep]
    exact (ih (fun j hj => step j (by omega))).next (step n (by omega))

theorem Ensures.map (hz : Ensures Q H z) (f : ∀ s, Q s → R s) : Ensures R H z := by
  cases z with
  | done s => exact f s hz
  | hit => exact hz

namespace Model

variable (m : Model S V)

/-- Local representation invariants for live contacts.
The numerical width may overestimate the actual number of labels. -/
structure Fits (s : S) : Prop where
  free : ∀ p i j, m.Free s p i j → i < m.width ∧ j < m.inputs
  edge : ∀ p i q j, m.Edge s p i q j → i < m.width ∧ j < m.width ∧ (p+q)%2 = 1

/-- A valid positive return is a *currently* present cross-block contact,
joining different roots at the prescribed odd level sum. -/
def Hit (P : S → Prop) (s : S) (k : ℕ) (u v : V) : Prop :=
  P s ∧ m.Fits s ∧ m.edge s u v = true ∧ m.separate s u v = true ∧
  m.sameRoot s u v = false ∧
  ∃ h i q j, m.vl s h i = some u ∧ m.vl s q j = some v ∧
    i < m.width ∧ j < m.width ∧ q ≤ k ∧ k < h ∧ h+q = 2*k+1 ∧
    ∀ a x b y, m.Edge s a x b y → h+q ≤ a+b

def Bound (s : S) (k : ℕ) := ∀ p i q j, m.Edge s p i q j → 2*k+1 ≤ p+q
def OpenBound (s : S) (k : ℕ) := ∀ p i j, m.Free s p i j → k ≤ p

/-- Cursor on the original-input scan within a fixed Grow level. -/
def LowerCursor (s : S) (k i j : ℕ) :=
  ∀ p a b, m.Free s p a b →
    k < p ∨ (k = p ∧ (i < a ∨ (i = a ∧ j ≤ b)))

/-- Cursor on the current level sum. Ties use the higher bucket slot
first and then the slot of the lower endpoint. -/
def UpperCursor (s : S) (k h i j : ℕ) :=
  ∀ p a q b, m.Edge s p a q b → p+q = 2*k+1 →
    h < p ∨ (h = p ∧ (i < a ∨ (i = a ∧ j ≤ b)))

structure Ready (P : S → Prop) (k : ℕ) (s : S) : Prop where
  good : P s
  fits : m.Fits s
  edge : m.Bound s k
  free : m.OpenBound s k

structure Growing (P : S → Prop) (k i j : ℕ) (s : S) : Prop where
  good : P s
  fits : m.Fits s
  edge : m.Bound s k
  free : m.LowerCursor s k i j

structure Grown (P : S → Prop) (k : ℕ) (s : S) : Prop where
  good : P s
  fits : m.Fits s
  edge : m.Bound s k
  free : m.OpenBound s (k+1)

structure Inspecting (P : S → Prop) (k h i j : ℕ) (s : S) : Prop extends m.Grown P k s where
  cursor : m.UpperCursor s k h i j

end Model
end UMP.HI
