import UMP.CostPanel
import UMP.RootScan

/-!
# Online batches of rank-two updates in a static root table

No estimate of the eventual number of pivots is used. The b-th full
batch comprises b consecutive pivots. A read includes all outstanding
outer products. The units for a full product count padded tile area,
before the rectangular multiplication exponent slack and constants.
-/

namespace UMP.Cost.ChainPanel

open Finset Real

structure State where
  flushed : ℕ
  pending : ℕ
  deriving Repr, DecidableEq

/-- Flush both outer products from each pivot together. -/
def push (s : State) : State :=
  if s.pending = s.flushed then ⟨s.flushed+1, 0⟩
  else ⟨s.flushed, s.pending+1⟩

def after : ℕ → State
  | 0 => ⟨0, 0⟩
  | t+1 => push (after t)

theorem inventory (t : ℕ) :
    (after t).pending ≤ (after t).flushed ∧
    (after t).flushed * ((after t).flushed + 1) + 2 * (after t).pending = 2*t := by
  induction t with
  | zero => exact ⟨le_rfl, rfl⟩
  | succ t ih =>
    rw [after, push]
    split
    · rename_i h
      constructor
      · exact Nat.zero_le _
      · dsimp
        rw [h] at ih
        nlinarith [ih.2]
    · constructor
      · dsimp
        omega
      · dsimp
        omega

theorem flush_bound (t : ℕ) :
    ((after t).flushed : ℝ) ≤ 2 * √(1 + (t : ℝ)) := by
  have h := (inventory t).2
  have hsq : (after t).flushed ^ 2 ≤ 2*t := by nlinarith
  have hr : ((after t).flushed : ℝ)^2 ≤ 2*(t:ℝ) := by exact_mod_cast hsq
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (t:ℝ) by positivity),
    Real.sqrt_nonneg (1 + (t:ℝ))]

theorem read_bound {i t : ℕ} (hi : i ≤ t) :
    (1 + 2 * (after i).pending : ℝ) ≤ 5 * √(1 + (t : ℝ)) := by
  have h₁ : ((after i).pending : ℝ) ≤ (after i).flushed := by
    exact_mod_cast (inventory i).1
  have h₂ : √(1 + (i:ℝ)) ≤ √(1 + (t:ℝ)) := by gcongr
  have h₃ : 1 ≤ √(1 + (t:ℝ)) := Real.one_le_sqrt.mpr (by simp)
  linarith [flush_bound i]

/-- An upper bound allowing a spare tile even when the division is exact. -/
def pad (w s : ℕ) := (w / s + 1) * s

def tile (b : ℕ) := 4 * b^2

def area (a c b : ℕ) := pad a (tile b) * pad c (tile b)

theorem pad_le {w s : ℕ} (h : s ≤ 4*w) : pad w s ≤ 5*w := by
  unfold pad
  rw [Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self w s
  omega

/-- Every level consumes two new rows and columns in each accepted step.
The tile side for a complete batch is within four times both dimensions. -/
theorem tile_le {t w b : ℕ} (hw : 2*t ≤ w) (h : b ≤ (after t).flushed) :
    tile b ≤ 4*w := by
  have hb : b^2 ≤ (after t).flushed^2 := by gcongr
  have hsq : (after t).flushed^2 ≤ 2*t := by nlinarith [(inventory t).2]
  exact Nat.mul_le_mul_left 4 (hb.trans (hsq.trans hw))

def flushArea (a c t : ℕ) :=
  ∑ i ∈ range (after t).flushed, area a c (i+1)

theorem flushArea_le {a c t : ℕ} (ha : 2*t ≤ a) (hc : 2*t ≤ c) :
    flushArea a c t ≤ (after t).flushed * (25*a*c) := by
  calc
    _ ≤ ∑ _i ∈ range (after t).flushed, 25*a*c := by
      apply sum_le_sum
      intro i hi
      have hb : i+1 ≤ (after t).flushed := mem_range.mp hi
      exact (Nat.mul_le_mul (pad_le (tile_le ha hb)) (pad_le (tile_le hc hb))).trans
        (by ring_nf; exact le_rfl)
    _ = _ := by simp

def reads (probes : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ range (t+1), probes i * (1 + 2 * (after i).pending)

theorem combined {a c t : ℕ} (ha : 2*t ≤ a) (hc : 2*t ≤ c)
    (probes : ℕ → ℕ) :
    (reads probes t : ℝ) + flushArea a c t ≤
      (5 * (∑ i ∈ range (t+1), (probes i : ℝ)) + 50*a*c) * √(1 + (t:ℝ)) := by
  have h₁ : (reads probes t : ℝ) ≤
      (∑ i ∈ range (t+1), (probes i : ℝ)) * (5 * √(1 + (t:ℝ))) := by
    unfold reads
    rw [Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro i hi
    push_cast
    exact mul_le_mul_of_nonneg_left (read_bound (Nat.le_of_lt_succ (mem_range.mp hi)))
      (by positivity)
  have h₂ : (flushArea a c t : ℝ) ≤ ((after t).flushed : ℝ) * (25*a*c) := by
    exact_mod_cast flushArea_le ha hc
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (flush_bound t) (by positivity))
  exact (add_le_add h₁ h₃).trans (by ring_nf; exact le_rfl)

/-- One pass, including the last unsuccessful search at time t. A flush
is charged immediately after its triggering success, before further reads. -/
def online (a c : ℕ) (probes : ℕ → ℕ) : ℕ → ℕ
  | 0 => probes 0
  | t+1 =>
    let s := after t
    online a c probes t +
      (if s.pending = s.flushed then area a c (s.flushed+1) else 0) +
      probes (t+1) * (1 + 2 * (push s).pending)

theorem online_eq (a c : ℕ) (probes : ℕ → ℕ) (t : ℕ) :
    online a c probes t = reads probes t + flushArea a c t := by
  induction t with
  | zero => simp [online, reads, flushArea, after]
  | succ t ih =>
    rw [online, ih]
    unfold reads flushArea
    rw [sum_range_succ _ (t+1), after]
    unfold push
    split
    · dsimp only
      rw [sum_range_succ _ (after t).flushed]
      omega
    · dsimp only
      omega

/-- One unit covers a constant number of scalar entries. The four terms
are liveness, three local demand scans (including stopped rows), retries
after failed children, and extraction of the two update factors. -/
def allowance (a c t : ℕ) :=
  c*(a+t+1) + (3*a+3)*(c+t) + 3*a + (a+c)*t

theorem allowance_le {a c t : ℕ} (ha : 2*t ≤ a) (hc : 2*t ≤ c)
    (pa : 0 < a) (pc : 0 < c) : allowance a c t ≤ 20*a*c := by
  have h₁ := Nat.mul_le_mul_left c (show a+t+1 ≤ 3*a by omega)
  have h₂ := Nat.mul_le_mul (show 3*a+3 ≤ 6*a by omega) (show c+t ≤ 2*c by omega)
  have h₃ := Nat.mul_le_mul_left (3*a) pc
  have h₄ := Nat.mul_le_mul_left c (show t ≤ a by omega)
  have h₅ := Nat.mul_le_mul_left a (show t ≤ c by omega)
  unfold allowance
  nlinarith

theorem online_bound {a c t : ℕ} (ha : 2*t ≤ a) (hc : 2*t ≤ c)
    (pa : 0 < a) (pc : 0 < c) {probes : ℕ → ℕ}
    (hp : ∑ i ∈ range (t+1), probes i ≤ allowance a c t) :
    (online a c probes t : ℝ) ≤
      150 * shape a c (1 + (t:ℝ)) * √(1 + (t:ℝ)) := by
  rw [online_eq, Nat.cast_add]
  apply (combined ha hc probes).trans
  have hh : ∑ i ∈ range (t+1), (probes i : ℝ) ≤ 20*a*c := by
    exact_mod_cast hp.trans (allowance_le ha hc pa pc)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold shape
  nlinarith [show 0 ≤ ((a:ℝ)+c)*(1+t) by positivity]

/-- At one level failed demands are totally ordered. The labels within
this level change only on returns of those demands. A pair already tied
is skipped and incurs no three-cursor scan. -/
def replay {c : ℕ} (col : Fin c → Fin c) :
    List (Fin c × Fin c) → (Fin c → Fin c) × ℕ
  | [] => (col,0)
  | (v,w)::xs =>
    if col v = col w then replay col xs
    else
      let q := replay (Root.merge col v w) xs
      (q.1, q.2+1)

theorem replay_le {c : ℕ} (col : Fin c → Fin c) (xs : List (Fin c × Fin c)) :
    Root.numClasses (replay col xs).1 + (replay col xs).2 ≤ Root.numClasses col := by
  induction xs generalizing col with
  | nil => simp [replay]
  | cons vw xs ih =>
    obtain ⟨v,w⟩ := vw
    rw [replay]
    split
    · exact ih col
    · rename_i h
      dsimp only
      have h₁ := Root.merge_decreases col v w h
      have h₂ := ih (Root.merge col v w)
      omega

abbrev Log (c : ℕ) := ℕ → List (Fin c × Fin c)

def labels {c : ℕ} (log : Log c) : ℕ → Fin c → Fin c
  | 0 => id
  | i+1 => (replay (labels log i) (log i)).1

def failed {c : ℕ} (log : Log c) (i : ℕ) := (replay (labels log i) (log i)).2

theorem failed_le {c : ℕ} (log : Log c) (k : ℕ) :
    ∑ i ∈ range k, failed log i ≤ c := by
  suffices ∑ i ∈ range k, failed log i + Root.numClasses (labels log k) ≤ c by omega
  induction k with
  | zero => simp [Root.numClasses, labels]
  | succ k ih =>
    rw [sum_range_succ, labels]
    have hh := replay_le (labels log k) (log k)
    unfold failed at *
    omega

/-- The position capping each column's already scanned prefix, including
retired and inactive slots. -/
abbrev Front (a c : ℕ) := ℕ → Fin c → Fin (a+1)

def advanced {a c : ℕ} (p : Front a c) (i : ℕ) :=
  ∑ v, ((p (i+1) v).val - (p i v).val)

theorem advanced_le {a c : ℕ} {p : Front a c}
    (hp : Monotone p) (k : ℕ) : ∑ i ∈ range k, advanced p i ≤ c*a := by
  unfold advanced
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin c, a := by
      apply sum_le_sum
      intro v _
      suffices ∑ i ∈ range k, ((p (i+1) v).val - (p i v).val) ≤ (p k v).val from
        this.trans (Nat.le_of_lt_succ (p k v).isLt)
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ]
        have h : (p k v).val ≤ (p (k+1) v).val := hp (Nat.le_succ k) v
        omega
    _ = _ := by simp

/-- A failed child causes one retry. The lower log can be empty for
the source panel. Charge one successful scan and pivot in each round
except the terminal one, which still includes its failed calls. -/
def fromLogs {a c : ℕ} (p : Front a c) (top : Log c) (low : Log a) (t i : ℕ) :=
  let hit := if i = t then 0 else 1
  advanced p i + c + (3*a+3)*(failed top i + hit) + 3*failed low i + (a+c)*hit

theorem fromLogs_le {a c : ℕ} {p : Front a c} (hp : Monotone p)
    (top : Log c) (low : Log a) (t : ℕ) :
    ∑ i ∈ range (t+1), fromLogs p top low t i ≤ allowance a c t := by
  have h : ∑ i ∈ range (t+1), (if i = t then (0:ℕ) else 1) = t := by
    rw [sum_range_succ]
    have he : ∑ i ∈ range t, (if i = t then (0:ℕ) else 1) = ∑ _i ∈ range t, 1 := by
      apply sum_congr rfl
      intro i hi
      simp [Nat.ne_of_lt (mem_range.mp hi)]
    simp [he]
  unfold fromLogs allowance
  simp only [sum_add_distrib, ← mul_sum, h, sum_const, card_range, smul_eq_mul]
  have h₁ := advanced_le hp (t+1)
  have h₂ := Nat.mul_le_mul_left (3*a+3) (failed_le top (t+1))
  have h₃ := Nat.mul_le_mul_left 3 (failed_le low (t+1))
  nlinarith

theorem online_from_logs {a c t : ℕ} (ha : 2*t ≤ a) (hc : 2*t ≤ c)
    (pa : 0 < a) (pc : 0 < c) {p : Front a c} (hp : Monotone p)
    (top : Log c) (low : Log a) :
    (online a c (fromLogs p top low t) t : ℝ) ≤
      150 * shape a c (1 + (t:ℝ)) * √(1 + (t:ℝ)) :=
  online_bound ha hc pa pc (fromLogs_le hp top low t)

end UMP.Cost.ChainPanel
