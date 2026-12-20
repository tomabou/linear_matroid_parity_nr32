import UMP.HIRoundShort

/-!
# Counting pair visits on the dynamic HI scheduler

A unit below means one Grow or AssignUpperLevel pair test. The bounds
include retired entries, empty input slots and the successful test in
the case of an early exit. They do not price the callbacks themselves.
-/

namespace UMP.HI

variable {S V : Type}

def Result.state : Result S V → S
  | .done s | .hit s _ _ _ => s

namespace Meter

abbrev Scored (S V : Type) := Result S V × ℕ

def seq (z : Scored S V) (f : S → Scored S V) : Scored S V :=
  match z.1 with
  | .done t => let y := f t; (y.1, z.2 + y.2)
  | .hit .. => z

def single (f : S → Result S V) (s : S) : Scored S V := (f s, 1)

def full (f : ℕ → S → Scored S V) : ℕ → S → Scored S V
  | 0, s => (.done s, 0)
  | n+1, s => seq (full f n s) (f n)

def short (lim : S → ℕ) (f : ℕ → S → Scored S V) : ℕ → ℕ → S → Scored S V
  | 0, _, s => (.done s, 0)
  | n+1, i, s => if i < lim s then seq (f i s) (short lim f n (i+1)) else (.done s, 0)

theorem seq_val (z : Scored S V) (f : S → Scored S V) :
    (seq z f).1 = z.1.next (fun s => (f s).1) := by
  rcases z with ⟨z,c⟩
  cases z <;> rfl

theorem full_val (f : ℕ → S → Scored S V) (n : ℕ) (s : S) :
    (full f n s).1 = sweep (fun j t => (f j t).1) n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [full, seq_val, ih, sweep]

theorem short_val (lim : S → ℕ) (f : ℕ → S → Scored S V) (n i : ℕ) (s : S) :
    (short lim f n i s).1 = compact lim (fun j t => (f j t).1) n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [short, compact]
    split
    · simp only [seq_val, ih]
    · rfl

abbrev Sizes := ℕ → ℕ

/-- A compositional bound billed to the list lengths *at exit*. -/
def Pays (L : S → Sizes) (c : Sizes → ℕ) (s : S) (z : Scored S V) :=
  L s ≤ L z.1.state ∧ z.2 ≤ c (L z.1.state)

variable {L : S → Sizes} {A B : Sizes → ℕ} {s : S} {z : Scored S V}

theorem Pays.seq {g : S → Scored S V} (a : Pays L A s z) (ma : Monotone A)
    (b : ∀ t, Pays L B t (g t)) : Pays L (fun x => A x + B x) s (Meter.seq z g) := by
  rcases z with ⟨z,c⟩
  cases z with
  | done t =>
    exact ⟨a.1.trans (b t).1, Nat.add_le_add (a.2.trans (ma (b t).1)) (b t).2⟩
  | hit => exact ⟨a.1, a.2.trans (Nat.le_add_right _ _)⟩

theorem full_cost {f : ℕ → S → Scored S V} {F : ℕ → Sizes → ℕ}
    (h : ∀ i s, Pays L (F i) s (f i s)) (mf : ∀ i, Monotone (F i)) (n : ℕ) (s : S) :
    Pays L (fun x => ∑ i ∈ Finset.range n, F i x) s (full f n s) := by
  induction n with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    simp only [full, Finset.sum_range_succ]
    exact ih.seq (fun _ _ ha => Finset.sum_le_sum fun i _ => mf i ha) (h n)

theorem short_cost {f : ℕ → S → Scored S V} {lim : Sizes → ℕ}
    (h : ∀ i s, Pays L A s (f i s)) (ma : Monotone A) (ml : Monotone lim)
    (n i : ℕ) (s : S) :
    Pays L (fun x => (lim x - i) * A x) s (short (fun t => lim (L t)) f n i s) := by
  induction n generalizing i s with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    rw [short]
    split
    next hi =>
      have a := (h i s).seq ma (ih (i+1))
      refine ⟨a.1, a.2.trans ?_⟩
      have hlt := hi.trans_le (ml a.1)
      generalize (L (seq (f i s) (short (fun t => lim (L t)) f n (i+1))).1.state) = x at hlt ⊢
      change A x + (lim x - (i+1))*A x ≤ (lim x-i)*A x
      rw [show lim x-i = 1+(lim x-(i+1)) by omega, Nat.add_mul, Nat.one_mul]
    next => exact ⟨le_rfl, Nat.zero_le _⟩

end Meter
end UMP.HI
