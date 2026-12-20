import UMP.UnitProbe
import UMP.HIMergeRankTail

/-! # A scalar bound for the common short-layer loop

The square is capped at the number of rows. In particular equality with
a square at the strict cutoff goes to the long suffix. No square root
primitive and no compile-time table of distances are used.
-/
namespace UMP.UnitCost.Boundary
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def hit : Code F (Unit × ℕ) Bool :=
  let j : Code F (Unit × ℕ) ℕ := .pipe .snd .inc
  let lo := Code.pipe (.both .rows (.both .snd .snd) : Code F (Unit × ℕ) _) .timesTo
  let hi := Code.pipe (.both .rows (.both j j)) .timesTo
  .branch (.pipe (.both lo .rows) .lt) (.pipe (.both hi .rows) .eq) (.bit false)

def rounds : Code F Unit ℕ :=
  let d : Code F Unit ℕ := .pipe (.pipe .zero .inc) .inc
  let u : Code F Unit ℕ := .pipe (.find .rows hit) .inc
  .pipe (.both (.pipe (.both u d) .quotient) d) .minus

theorem hit_spec (A : PairMatrix F r n) (hr : 0 < r) (i : ℕ) :
    ((hit.run A ((),i)).1 = true ↔ (r-1).sqrt = i) ∧
    (hit.run A ((),i)).2 ≤ 40 := by
  have eq : (r-1).sqrt = i ↔ i*i < r ∧ r ≤ (i+1)*(i+1) := by
    rw [le_antisymm_iff, ← Nat.lt_succ_iff, Nat.sqrt_lt', Nat.le_sqrt', sq, sq, Nat.succ_eq_add_one]
    omega
  rw [eq]
  by_cases b : min r (i*i) < r <;>
    simp only [hit,Code.run,decide_eq_true_eq,b,↓reduceIte] <;>
    simp <;> omega

theorem rounds_spec (A : PairMatrix F r n) (hr : 0 < r) :
    (rounds.run A ()).1 = HI.longLayer r - 2 ∧
    (rounds.run A ()).2 ≤ 24+43*r := by
  let p : Code F Unit ℕ := .find .rows hit
  have val : (p.run A ()).1 = (r-1).sqrt := by
    rcases find_spec A .rows hit () with ⟨_,yes⟩|⟨_,no⟩
    · exact ((hit_spec A hr _).1.mp yes).symm
    · have le : (r-1).sqrt < r := by have := Nat.sqrt_le_self (r-1); omega
      exact False.elim (no _ le ((hit_spec A hr _).1.mpr rfl))
  have cost : (p.run A ()).2 ≤ 1+2+r*(40+3) :=
    find_le A .rows hit () 40 (fun j => (hit_spec A hr j).2)
  unfold rounds
  change (((p.run A ()).1+1)/2-2 = _) ∧ _
  rw [val]
  constructor
  · unfold HI.longLayer
    omega
  · change (p.run A ()).2+1+1+5+1+1+1+5+1+1+1 ≤ _
    omega

end UMP.UnitCost.Boundary
