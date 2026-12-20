import UMP.Search
import UMP.StoredFast
import UMP.CandidatesPhase

/-!
# Exact deterministic layered solver

Tabulated numerical passes exhaust distances 1 and 3. Remaining passes
use the combinatorial label generator and numerical independence tests.
The solver uses no enumeration of the coefficient field. The split at
the square root bounds successful long changes, not search instructions.
-/

namespace UMP.Layered

open Layers Dictionary Finset
open scoped Real
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def cutoff (r : ℕ) := max 2 ((r.sqrt + 1) / 2)

def early (A : PairMatrix F r n) :=
  let x := Stored.fast A
  let y := walk r (seek A) (cutoff r - 2) 2 x.2
  (x.1 ++ y.1, y.2)

def late (A : PairMatrix F r n) :=
  walk r (seek A) (r/2 - cutoff r) (cutoff r) (early A).2

def run (A : PairMatrix F r n) :=
  let x := early A
  let y := walk r (seek A) (r/2 - cutoff r) (cutoff r) x.2
  (x.1 ++ y.1, y.2)

def solve (A : PairMatrix F r n) := (run A).2

theorem early_spec (A : PairMatrix F r n) :
    Ready A (cutoff r) (early A).2 ∧
    (∀ {l u}, Route A (early A).2 l u → Route A ∅ ((early A).1 ++ l) u) := by
  obtain ⟨h1,h2,h3⟩ := Three.numerical_spec_field A
  have hp : Ready A 2 (Three.numerical A).2 := ⟨h1,h2⟩
  have hs := walk_spec (seek_exact A) hp (cutoff r - 2)
  rw [show 2 + (cutoff r - 2) = cutoff r by unfold cutoff; omega] at hs
  unfold early
  rw [Stored.fast_eq]
  refine ⟨hs.ready, ?_⟩
  intro l u h
  dsimp only
  rw [List.append_assoc]
  exact h3 (hs.join h)

theorem late_route (A : PairMatrix F r n) :
    Route A (early A).2 (late A).1 (late A).2 :=
  Layers.route (seek_exact A) (early_spec A).1 (f := r/2 - cutoff r) (by omega)

theorem route (A : PairMatrix F r n) :
    Route A ∅ (run A).1 (solve A) :=
  (early_spec A).2 (late_route A)

theorem optimal (A : PairMatrix F r n) : Optimal A (solve A) := (route A).optimal

theorem small (A : PairMatrix F r n) (hr : r ≤ 5) : run A = Stored.fast A := by
  have hb : r.sqrt ≤ 2 := by
    have := Nat.sqrt_le' r
    by_contra! h
    nlinarith
  have e : cutoff r = 2 := by unfold cutoff; omega
  simp only [run,early,e,show r/2 - 2 = 0 by omega, Nat.sub_self,walk,List.append_nil]

theorem long_count (A : PairMatrix F r n) :
    (late A).1.length * (2*cutoff r+2) ≤ r ∧ (late A).1.length ≤ r.sqrt := by
  have hl := late_route A
  have hc := hl.length
  have h : (late A).1.length * (2*cutoff r+2) ≤ r := by
    by_cases he : (late A).1 = []
    · simp [he]
    · obtain ⟨t,g⟩ : ∃ t, Gain A (early A).2 t := by
        by_contra hn
        have ho := (optimal_iff_no_gain (early_spec A).1.1).mpr hn
        have hh := ho.2 _ hl.optimal.1
        have := List.length_pos_iff.mpr he
        omega
      obtain ⟨v,hv,_⟩ := nearest g
      have hd := (early_spec A).1.2 _ hv.1
      have hu := gap (early_spec A).1.1 hv hl.optimal
      rw [hc, Nat.add_sub_cancel_left] at hu
      exact (Nat.mul_le_mul_left _ (by omega)).trans hu
  refine ⟨h,?_⟩
  by_contra! hn
  have hd : r.sqrt+1 ≤ 2*cutoff r+2 := by unfold cutoff; omega
  exact (Nat.lt_succ_sqrt r).not_ge ((Nat.mul_le_mul hn hd).trans h)

theorem verified (A : PairMatrix F r n) :
    let path := (run A).1
    Optimal A (solve A) ∧ path.length = (solve A).card ∧
    (∃ W, Execution A ∅ univ path (solve A) W ∧ PivotOK (initial A) (solve A) W ∧
      (univ \ W).card = 2 * path.length) ∧
    path = (early A).1 ++ (late A).1 ∧ (late A).1.length ≤ r.sqrt ∧
    (∀ q ∈ Icc 1 r, q * lengths ∅ path q ≤ r) ∧
    (∑ q ∈ Icc 1 r, (lengths ∅ path q : ℝ) ≤ r * (1 + Real.log r)) ∧
    (0 < r → ∑ d ∈ Cost.short r, √(1 + (Cost.multiplicity r (lengths ∅ path) d : ℝ)) ≤
      3 * √(r:ℝ) * (1 + Real.log r)) := by
  have h := route A
  obtain ⟨W,he⟩ := (from_input A _ _).mp h
  have hd := h.deficit (comparison A)
  exact ⟨h.optimal,by simpa using h.length.symm,⟨W,he,he.cumulative (initial A)⟩,
    rfl,(long_count A).2,hd,h.weighted,fun hr => Cost.root_sum_bound hr hd⟩

end UMP.Layered
