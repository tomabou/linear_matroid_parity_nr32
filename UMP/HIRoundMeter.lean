import UMP.HIRoundCount

/-!
# Pair counts for all HI rounds, including early returns

The only local size requirement here is that changing the state does
not decrease list lengths. A retiring vertex leaves a vacant slot.
-/

namespace UMP.HI.Model.Span

open Meter

variable {S V : Type} {m : Model S V} (b : Span m)

structure AppendOnly : Prop where
  discover : ∀ s k u v flag, b.limit s ≤ b.limit (m.discover s k u v flag)
  merge : ∀ s k u v, b.limit s ≤ b.limit (m.merge s k u v)

/-- With basis endpoints first, an odd-level Grow only needs the
basis prefix. A full-length prefix is always admissible. -/
structure Prefix (m : Model S V) where
  size : ℕ → ℕ
  valid : ∀ s k i j, m.Free s k i j → j < m.inputs → j < size k

variable (p : Prefix m)

theorem Prefix.silent (s : S) (k i j : ℕ) (hj : p.size k ≤ j) (h : j < m.inputs) :
    m.growOne k i j s = .done s := by
  unfold growOne
  split
  · next u v hu hv =>
      split
      · next ok =>
          obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
          exact False.elim ((Nat.not_lt.mpr hj) (p.valid s k i j ⟨u,v,hu,hv,a,b⟩ h))
      · rfl
  · rfl

theorem Prefix.short_eq (k i : ℕ) : compact (fun _ => p.size k)
    (m.growOne k i) m.inputs 0 = sweep (m.growOne k i) m.inputs := by
  have aux (n a : ℕ) (ha : a+n ≤ m.inputs) (s : S) :
      compact (fun _ => p.size k) (m.growOne k i) n a s =
        sweep (fun j => m.growOne k i (a+j)) n s := by
    induction n generalizing a s with
    | zero => rfl
    | succ n ih =>
      rw [compact]
      split
      · rw [sweep_cons]
        simp only [Nat.add_zero]
        congr 1
        funext t
        rw [ih _ (by omega)]
        congr 2
        funext j
        rw [show a+1+j = a+(j+1) by omega]
      · suffices ∀ n', n' ≤ n+1 → sweep (fun j => m.growOne k i (a+j)) n' s = .done s from
          (this _ le_rfl).symm
        intro l hl
        induction l with
        | zero => rfl
        | succ l ihl =>
          rw [sweep, ihl (by omega)]
          exact p.silent s k i (a+l) (by omega) (by omega)
  funext t
  simpa using aux m.inputs 0 (by omega) t

def countLower (k : ℕ) :=
  short (fun s => b.limit s k)
    (fun i => short (fun _ => p.size k) (fun j => single (m.growOne k i j)) m.inputs 0) m.width 0

def countBucket (k h : ℕ) :=
  short (fun s => b.limit s h) (fun i =>
    short (fun s => b.limit s (2*k+1-h))
      (fun j => single (m.inspectOne k h i j)) m.width 0) m.width 0

def countUpper (k : ℕ) :=
  full (fun a => b.countBucket k (k+1+a)) (k+1)

def countRound (k : ℕ) (s : S) :=
  Meter.seq (b.countLower p k s) (b.countUpper k)

def countRounds := full (b.countRound p)

def countFreeze (k : ℕ) (s : S) :=
  Meter.seq (b.countRounds p k s) (b.countLower p k)

theorem countLower_val (k : ℕ) (s : S) : (b.countLower p k s).1 = b.lower k s := by
  simp only [countLower, lower, short_val, single, p.short_eq]

theorem countBucket_val (k h : ℕ) (s : S) : (b.countBucket k h s).1 = b.upperBucket k h s := by
  simp only [countBucket, upperBucket, short_val, single]

theorem countUpper_val (k : ℕ) (s : S) : (b.countUpper k s).1 = b.upper k s := by
  simp only [countUpper, upper, full_val, countBucket_val]

theorem countRound_val (k : ℕ) (s : S) : (b.countRound p k s).1 = b.round k s := by
  simp only [countRound, round, seq_val, countLower_val, countUpper_val]

theorem countRounds_val (k : ℕ) (s : S) : (b.countRounds p k s).1 = m.rounds k s := by
  rw [← b.rounds_eq]
  simp only [countRounds, rounds, full_val, countRound_val]

theorem countFreeze_val (k : ℕ) (s : S) : (b.countFreeze p k s).1 = m.freeze k s := by
  simp only [countFreeze, Model.freeze, seq_val, countRounds_val, countLower_val, lower_eq]

def upperCost (k : ℕ) (x : Sizes) :=
  ∑ a ∈ Finset.range (k+1), x (k+1+a) * x (2*k+1-(k+1+a))

def roundCost (n : Sizes) (k : ℕ) (x : Sizes) := x k * n k + upperCost k x

def roundsCost (n : Sizes) (k : ℕ) (x : Sizes) := ∑ j ∈ Finset.range k, roundCost n j x

theorem roundCost_mono (n : Sizes) (k : ℕ) : Monotone (roundCost n k) := by
  intro x y h
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (h _))
    (Finset.sum_le_sum fun _ _ => Nat.mul_le_mul (h _) (h _))

variable {b} {p}

theorem AppendOnly.grow (mono : b.AppendOnly) (k i j : ℕ) (s : S) :
    Pays b.limit (fun _ => 1) s (single (m.growOne k i j) s) := by
  refine ⟨?_, le_rfl⟩
  simp only [single, growOne]
  split
  · split
    · exact mono.discover _ _ _ _ _
    · exact le_rfl
  · exact le_rfl

theorem AppendOnly.inspect (mono : b.AppendOnly) (k h i j : ℕ) (s : S) :
    Pays b.limit (fun _ => 1) s (single (m.inspectOne k h i j) s) := by
  refine ⟨?_, le_rfl⟩
  simp only [single, inspectOne]
  split
  · split
    · split
      · exact mono.merge _ _ _ _
      · exact le_rfl
    · exact le_rfl
  · exact le_rfl

theorem AppendOnly.lower (mono : b.AppendOnly) (p : Prefix m) (k : ℕ) (s : S) :
    Pays b.limit (fun x => x k * p.size k) s (b.countLower p k s) := by
  apply short_cost (A := fun _ => p.size k) (lim := fun x => x k)
  · intro i t
    simpa using short_cost (lim := fun _ => p.size k) (mono.grow k i)
      monotone_const monotone_const m.inputs 0 t
  · exact monotone_const
  · exact fun _ _ h => h _

theorem AppendOnly.bucket (mono : b.AppendOnly) (k h : ℕ) (s : S) :
    Pays b.limit (fun x => x h * x (2*k+1-h)) s (b.countBucket k h s) := by
  apply short_cost (A := fun x => x (2*k+1-h)) (lim := fun x => x h)
  · intro i t
    simpa using short_cost (lim := fun x => x (2*k+1-h)) (mono.inspect k h i)
      monotone_const (fun _ _ hl => hl _) m.width 0 t
  · exact fun _ _ hl => hl _
  · exact fun _ _ hl => hl _

theorem AppendOnly.upper (mono : b.AppendOnly) (k : ℕ) (s : S) :
    Pays b.limit (upperCost k) s (b.countUpper k s) := by
  exact full_cost (F := fun a x => x (k+1+a) * x (2*k+1-(k+1+a)))
    (fun a => mono.bucket k (k+1+a)) (fun _ _ _ hl => Nat.mul_le_mul (hl _) (hl _)) (k+1) s

theorem AppendOnly.round (mono : b.AppendOnly) (p : Prefix m) (k : ℕ) (s : S) :
    Pays b.limit (roundCost p.size k) s (b.countRound p k s) :=
  (mono.lower p k s).seq (fun _ _ hl => Nat.mul_le_mul_right _ (hl _)) (mono.upper k)

theorem AppendOnly.rounds (mono : b.AppendOnly) (p : Prefix m) (k : ℕ) (s : S) :
    Pays b.limit (roundsCost p.size k) s (b.countRounds p k s) :=
  full_cost (mono.round p) (roundCost_mono _) k s

theorem AppendOnly.freeze (mono : b.AppendOnly) (p : Prefix m) (k : ℕ) (s : S) :
    Pays b.limit (fun x => roundsCost p.size k x + x k * p.size k) s (b.countFreeze p k s) :=
  (mono.rounds p k s).seq
    (fun _ _ h => Finset.sum_le_sum fun j _ => roundCost_mono _ j h) (mono.lower p k)

end UMP.HI.Model.Span
