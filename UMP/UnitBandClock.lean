import UMP.UnitBandSpec

/-!
# A uniform price for every access to a delayed coefficient

This price is computed from the number of actual hits at exit. It
bounds every read, including reads in failed comparisons and the
refresh immediately after the last commit. The program has no need
to predict the final height of the triangular schedule.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))

def ticks (t : ℕ) := 1+2*(after t).flushed

theorem steady {i t : ℕ} (h : i ≤ t) : (after i).pending ≤ (after t).flushed := by
  induction h with
  | refl => exact (inventory _).1
  | step _ ih =>
    rw [after,push]
    split <;> dsimp only <;> omega

theorem ticks_le (t : ℕ) : (ticks t : ℝ) ≤ 5 * multiple t := by
  have a : ((after t).flushed:ℝ) ≤ 2 * multiple t := flush_bound t
  unfold ticks
  push_cast
  linarith [one_le t]

def light (t : ℕ) : (k : ℕ) → (staged F B x y o k).Store → Prop
  | 0 => fun _ => True
  | k+1 => fun m =>
    (∀ j i, (ScanCost.readScalar m.1 j i).2 ≤ 8*ticks t) ∧ light t k m.2

theorem light_of_sync (t k i : ℕ) (h : i ≤ t) (m : (staged F B x y o k).Store)
    (v : (staged F B x y o k).sync m i) : light F B x y o t k m := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih _ v.2⟩
    intro j a
    rw [ScanCost.readScalar_spec,ticks]
    have e : m.1.tail.length = 2*(after i).pending := v.1.2
    dsimp only
    have := steady h
    omega

section Trace
variable {R S T M : Type} [DecidableEq R] (a : Kit R S T M)

def onTrace (ok : M → Prop) : List (R × R) → M → Registry R S → Prop
  | [],m,_ => ok m
  | (i,j)::l,m,s =>
    let b := ScanCost.openOne (a.live m) (a.ask m) i j s
    ok m ∧ match b.1.out with
    | none => onTrace ok l m b.1.state
    | some t => onTrace ok l (a.advance m i j t).1 b.1.state

theorem onTrace_of_next {sync : M → ℕ → Prop} {t : ℕ} {ok : M → Prop}
    (test : ∀ m i, i ≤ t → sync m i → ok m)
    (next : ∀ m i, sync m i → ∀ x y p, sync (a.advance m x y p).1 (i+1))
    (l : List (R × R)) (m : M) (s : Registry R S) (i : ℕ)
    (h : sync m i) (hi : i+(a.walk l m s).1.pivots.length ≤ t) :
    onTrace a ok l m s := by
  induction l generalizing m s i with
  | nil => exact test m i (by omega) h
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    have start := test m i (by omega) h
    rw [onTrace]
    refine ⟨start,?_⟩
    rw [Kit.walk,Kit.proceed] at hi
    dsimp only at hi ⊢
    split
    · next e =>
      rw [e] at hi
      exact ih _ _ _ h hi
    · next p e =>
      rw [e] at hi
      simp only [List.length_cons] at hi
      exact ih _ _ _ (next m i h x y p) (by rw [Kit.walk]; omega)

end Trace
end UMP.UnitBand
