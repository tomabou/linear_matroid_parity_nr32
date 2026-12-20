import UMP.DictionaryThreeStep
import UMP.PanelsOrdered
import UMP.Sweep

/-!
# Executable numerical blocking of all gains of length one and three

Run the numerical singleton sweep, restore the completed dictionary at
that selection, and repeat the two-level length-three test until exhausted.
An accepted change restores the entire canonical dictionary from explicit
row and column labels. This version proves semantic correctness without
the fast algorithm's amortized cost.
-/

namespace UMP.Dictionary.Three

open Finset Augment Panels.Exec

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s : Selection n} {Z : Finset (Fin r)}

/-- Initial fundamental table in canonical order. -/
def input (A : PairMatrix F r n) : Data (∅ : Selection n) (univ : Finset (Fin r)) F :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun z => A z.val j) i

omit [DecidableEq F] in
theorem input_eq (A : PairMatrix F r n) : input A = fundamental (initial A) := by
  ext i j
  cases i with
  | inl p => exact (Finset.notMem_empty _ p.1.property).elim
  | inr z => exact (congrArg (fun M => M z.val j) (initial_table A)).symm

def loop : ℕ → (s : Selection n) → (Z : Finset (Fin r)) → Data s Z F →
    List (Selection n) × Selection n
  | 0, s, _, _ => ([],s)
  | k+1, s, Z, M =>
    match next M with
    | none => ([],s)
    | some (t,W) =>
      let tail := loop k t W (restoreOrdered s t Z W M)
      (t :: tail.1, tail.2)

def numerical (A : PairMatrix F r n) : List (Selection n) × Selection n :=
  let x := UnitPhase.numerical A
  let M := restoreOrdered ∅ x.chosen univ x.active (input A)
  let y := loop (r/2+1) x.chosen x.active M
  (x.path ++ y.1, y.2)

structure Closed (A : PairMatrix F r n) (s : Selection n)
    (out : List (Selection n) × Selection n) : Prop where
  feasible : Independent A out.2
  count : out.2.card = s.card + out.1.length
  lower : ∀ t, Gain A out.2 t → 5 ≤ distance out.2 t
  join : ∀ {l u}, Route A out.2 l u → Route A s (out.1 ++ l) u

omit [DecidableEq F] in
theorem still_blocked {t : Selection n} (hs : Independent A s) (step : Shortest A s t)
    (len : distance s t = 3) : Blocked A t := by
  intro j hj ok
  obtain ⟨g,hg⟩ := UnitPhase.accepted hj ok
  have := nondecreasing hs step g.1
  omega

theorem loop_spec (h : Completed A s Z) (b : Blocked A s) {fuel : ℕ}
    (hf : r < 2*(s.card + fuel + 1)) :
    Closed A s (loop fuel s Z (fundamental h)) := by
  induction fuel generalizing s Z with
  | zero =>
    refine ⟨h.independent,rfl,?_,fun a => a⟩
    intro t g
    change Gain A s t at g
    have := g.1.bound
    have := g.2
    omega
  | succ k ih =>
    have step := next_spec h b
    rw [loop]
    cases he : next (fundamental h) with
    | none =>
      rw [he] at step
      exact ⟨h.independent,rfl,step,fun a => a⟩
    | some p =>
      obtain ⟨t,W⟩ := p
      rw [he] at step
      obtain ⟨g,len,hw,ht⟩ := step
      have size := g.1.2
      have tail := ih ht (still_blocked h.independent g len) (by omega)
      simp only [restoreOrdered_spec h ht hw]
      refine ⟨tail.feasible,?_,tail.lower,fun a => .advance h.independent g (tail.join a)⟩
      simp only [List.length_cons,tail.count,size]
      omega

theorem numerical_spec [Fintype F] (A : PairMatrix F r n) :
    Independent A (numerical A).2 ∧
    (∀ t, Gain A (numerical A).2 t → 5 ≤ distance (numerical A).2 t) ∧
    (∀ {l u}, Route A (numerical A).2 l u → Route A ∅ ((numerical A).1 ++ l) u) := by
  obtain ⟨eq,⟨h,_⟩,_⟩ := UnitPhase.numerical_spec A
  have chosen : (UnitPhase.numerical A).chosen = (UnitPhase.first A).2 := congrArg Prod.snd eq
  have path : (UnitPhase.numerical A).path = (UnitPhase.first A).1 := congrArg Prod.fst eq
  have blocked : Blocked A (UnitPhase.numerical A).chosen := by rw [chosen]; exact after_unit A
  have done := loop_spec h blocked (fuel := r/2+1) (by omega)
  unfold numerical
  simp only [input_eq,restoreOrdered_spec (initial A) h (subset_univ _)]
  refine ⟨done.feasible,done.lower,?_⟩
  intro l u route
  have join := done.join route
  rw (occs := .pos [1]) [chosen] at join
  rw [path,List.append_assoc]
  exact (UnitPhase.sweep_spec (List.finRange n) (independent_empty A)).join join

end UMP.Dictionary.Three
