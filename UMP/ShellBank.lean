import UMP.ShellSplit

/-!
# Amortized costs on comparison domains (§5.5)

`Bank` is the numerical projection of one branch of the row-comparison
algorithm. It tracks the unscanned part of the one comparison that can be
suspended. In particular it does *not* attach a fresh merge credit to a row
when it is promoted to representative.

`Run` allows probes, resumptions, merges, retirements and fresh rows to be
interleaved arbitrarily with restrictions and weighted splitting. The theorem
`Run.rank_charge` counts these on the same tree, even if the number of columns
is exponential in rank. Its hypothesis on number of bins counts only the
nontrivial branches and terminal groups.
-/
namespace UMP.Shell

structure Bank where
  cols : Nat
  rows : Nat
  classes : Nat
  unread : Nat
deriving Repr

namespace Bank

/-- Every initial row has its own class. -/
def initial (a c : Nat) : Bank := ⟨c, a, a, c⟩

/-- One class credit, one interruption and one inactivity credit per row,
and the unspent part of the current comparison. -/
def energy (s : Bank) : Nat := (s.rows + s.rows + s.classes) * s.cols + s.unread

/-- Intersect the comparison with the surviving columns. Leaving an
overestimate of the unread suffix is safe, even when columns disappear. -/
def restrict (s : Bank) (c : Nat) : Bank := { s with cols := c }

theorem initial_energy (a c : Nat) :
    (initial a c).energy ≤ 3 * ((1+a)*c) := by
  simp only [energy, initial]
  grind

theorem restrict_energy (s : Bank) (c : Nat) (h : c ≤ s.cols) :
    (s.restrict c).energy ≤ s.energy := by
  simp only [energy, restrict]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

/-- A single numerical event. The two natural indices are fresh entry area
and comparison work. `deactivate` accounts up front for all subsequent
one-time mismatch tests on this row in the branch. `drop` discards an empty
class. For a representative's removal the hidden successor gets no new credit.
-/
inductive Event : Bank → Nat → Nat → Bank → Prop where
  | enter (w r c f : Nat) :
      Event ⟨w,r,c,f⟩ w 0 ⟨w,r+1,c+1,f⟩
  | probe (w r c f : Nat) :
      Event ⟨w,r,c,f+1⟩ 0 1 ⟨w,r,c,f⟩
  | skip (w r c f : Nat) :
      Event ⟨w,r,c,f+1⟩ 0 0 ⟨w,r,c,f⟩
  | merge (w r c f : Nat) :
      Event ⟨w,r,c+1,f⟩ 0 0 ⟨w,r,c,w⟩
  | interrupt (w r c f : Nat) :
      Event ⟨w,r+1,c,f⟩ 0 0 ⟨w,r,c,w⟩
  | deactivate (w r c f : Nat) :
      Event ⟨w,r+1,c,f⟩ 0 w ⟨w,r,c,w⟩
  | retire (w r c f : Nat) :
      Event ⟨w,r+1,c,f⟩ 0 0 ⟨w,r,c,f⟩
  | inactive (w r c f : Nat) :
      Event ⟨w,r+1,c,f⟩ 0 w ⟨w,r,c,f⟩
  | drop (w r c f : Nat) :
      Event ⟨w,r,c+1,f⟩ 0 0 ⟨w,r,c,f⟩

theorem Event.pay {s s' : Bank} {fresh cost : Nat} (ev : Event s fresh cost s') :
    cost + s'.energy ≤ s.energy + 3*fresh := by
  cases ev <;> simp only [energy] <;> grind

/-- A maximal branch can be cut between any two numerical operations.
The retained (heaviest) branch inherits the actual numerical state,
whereas the light one is initialized anew. `cap` is the local packing
condition: rows of a fresh uniform rectangle fit the eligible columns'
static weights. This condition concerns simultaneous sizes, not total work. -/
inductive Run : Bank → Split → Nat → Nat → Prop where
  | finish (s : Bank) (weight : Nat) :
      Run s (.stop weight) 0 0
  | step {s s' : Bank} {t : Split} {i j f k : Nat} :
      Event s i j s' → Run s' t f k → Run s t (i+f) (j+k)
  | shed {s : Bank} {t : Split} {w z f k : Nat}
      (subset : w ≤ s.cols) :
      Run (s.restrict w) t f k → Run s (.cut t z) f k
  | fork {s : Bank} {t u : Split} {w v a f g i j : Nat}
      (parts : w+v = s.cols) (heavy : u.weight ≤ t.weight)
      (cap : (1+a)*v ≤ u.weight) :
      Run (s.restrict w) t f i → Run (initial a v) u g j →
      Run s (.fork t u) (f+g) (i+j)

theorem Run.charge {s : Bank} {t : Split} {f k : Nat} (run : Run s t f k) :
    k ≤ s.energy + 3*f + 3*t.moves := by
  induction run with
  | finish => omega
  | step ev _ ih =>
    have hp := ev.pay
    omega
  | shed sub _ ih =>
    have hp := restrict_energy _ _ sub
    simp only [Split.moves]
    omega
  | @fork s t u w v a _ _ _ _ parts heavy cap _ _ ih₁ ih₂ =>
    have hp := restrict_energy s w (by omega)
    have hl := initial_energy a v
    rw [Split.attach_cost t u heavy]
    omega

/-- Including an initial and final pass and the copies themselves. -/
theorem Run.full_charge {a c : Nat} {t : Split} {f k : Nat}
    (run : Run (initial a c) t f k) (packed : (1+a)*c ≤ t.weight) :
    k + t.moves + 2*t.weight ≤ 3*f + 5*t.weight + 4*t.moves := by
  have hp := run.charge
  have hi := initial_energy a c
  omega

theorem Run.charge_bins {a c : Nat} {t : Split} {f k B : Nat}
    (run : Run (initial a c) t f k) (packed : (1+a)*c ≤ t.weight)
    (n : t.bins ≤ B) :
    k + t.moves + 2*t.weight ≤ 3*f + (4*B.log2 + 13)*t.weight := by
  have h₁ := run.full_charge packed
  have h₂ := t.moves_log n
  grind

/-- Every snapshot has at most r+d+1 nontrivial components; one terminal bin
per component per snapshot and the final components are allowed. -/
theorem Run.rank_charge {a c : Nat} {t : Split} {f k r d T : Nat}
    (run : Run (initial a c) t f k) (packed : (1+a)*c ≤ t.weight)
    (n : t.bins ≤ (T+2)*(r+d+1)) (hd : d ≤ r) (hT : T ≤ r) :
    k + t.moves + 2*t.weight ≤ 3*f + (12*(r+2).log2 + 21)*t.weight := by
  have hn : t.bins ≤ (r+2)^3 := by
    apply Nat.le_trans n
    have h₁ : r+d+1 ≤ (r+2)^2 := by grind
    have h₂ := Nat.mul_le_mul (Nat.add_le_add_right hT 2) h₁
    rw [Nat.pow_succ, Nat.mul_comm ((r+2)^2)]
    exact h₂
  have h₃ := run.full_charge packed
  have h₄ := t.moves_rank hn
  grind

end Bank
end UMP.Shell
