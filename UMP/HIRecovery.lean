import UMP.HIHitWork
import UMP.ReservePipeline

/-! # Recovering from a rejected contact at the certified lower bound -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a k : ℕ} {s : UMP.Selection n}
  {A : PairMatrix F r n}

/-- Only used after a candidate fails validation. No HI invocation occurs here. -/
def recover (A : PairMatrix F r n) : ℕ → ℕ → UMP.Selection n → UMP.Reserve.Round n
  | 0,_,s => ⟨([],s),0⟩
  | f+1,a,s =>
    if skip r a s then ⟨([],s),0⟩
    else
      let p := UMP.Reserve.cached A (a-1) (labels s) s
      let q := recover A f (a+1) p.answer.2
      ⟨(p.answer.1 ++ q.answer.1,q.answer.2),p.calls + q.calls⟩

omit [DecidableEq F] in
theorem finish {s : UMP.Selection n} (ho : Optimal A s) : Route A s [] s :=
  .halt ho.1 ((optimal_iff_no_gain ho.1).mp ho)

omit [DecidableEq F] in
theorem advanceBound (hs : Ready A a s) (ht : Ready A k s) : Ready A (max a k) s :=
  ⟨hs.1,fun t g => by have := hs.2 t g; have := ht.2 t g; omega⟩

theorem recover_route (f : ℕ) (ha : 1 ≤ a) (hs : Ready A a s) (hr : r < 2*(a+f)+2) :
    let z := recover A f a s
    Route A s z.answer.1 z.answer.2 := by
  induction f generalizing s a with
  | zero => exact finish (hs.optimal (by simp only [skip,decide_eq_true_eq]; omega))
  | succ f ih =>
    rw [recover]
    split
    · next h => exact finish (hs.optimal h)
    · rw [UMP.Reserve.cached_eq]
      have step := UMP.Reserve.once_spec ha hs
      exact step.join (ih (a := a+1) (by omega) step.ready (by omega))

/-- A bound for the explicitly counted rank tests in recovery. -/
def allowance (q r a : ℕ) :=
  (r/2).choose a * (UMP.Reserve.width q a).choose (a+1)

def window (q r : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | f+1,a => allowance q r a + window q r f (a+1)

theorem recover_tests [Fintype F] (f : ℕ) (ha : 1 ≤ a) (hs : Ready A a s) :
    (recover A f a s).calls ≤ window (Fintype.card F) r f a := by
  induction f generalizing s a with
  | zero => exact le_rfl
  | succ f ih =>
    rw [recover,window]
    split
    · exact Nat.zero_le _
    · rw [UMP.Reserve.cached_eq]
      have b : s.card ≤ r/2 := by have := hs.1.bound; omega
      exact Nat.add_le_add ((UMP.Reserve.once_tests A ha s).trans
        (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ b)))
        (ih (by omega) (UMP.Reserve.once_spec ha hs).ready)

/-- Pair tests belong to the measured scheduler. The representative rank
tests in the fallback are separate. A contact may also need a path check. -/
structure Trace (n : ℕ) where
  path : List (UMP.Selection n)
  answer : UMP.Selection n
  runs : ℕ
  pairs : ℕ
  contacts : ℕ
  tests : ℕ
  recovery : Option ℕ
  gaussian : ℕ

def stop (s : UMP.Selection n) : Trace n := ⟨[],s,0,0,0,0,none,0⟩

def Trace.prepend (p : Trace n) (l : List (UMP.Selection n)) (ticks hits tests : ℕ)
    (fee : ℕ := 0) :
    Trace n :=
  ⟨l ++ p.path,p.answer,p.runs+1,ticks+p.pairs,hits+p.contacts,tests+p.tests,p.recovery,fee+p.gaussian⟩

def Measured (r : ℕ) (p : Trace n) :=
  p.pairs ≤ p.runs * (3*(2*n)*r) ∧ p.contacts ≤ p.runs ∧
    p.gaussian ≤ p.contacts * gaussianLimit r n

theorem measured_stop (s : UMP.Selection n) : Measured r (stop s) := by simp [Measured,stop]

theorem Measured.add {p : Trace n} {ticks hits : ℕ} (m : Measured r p)
    (l : List (UMP.Selection n)) (tests : ℕ) (b : ticks ≤ 3*(2*n)*r) (h : hits ≤ 1)
    (fee : ℕ := 0) (pay : fee ≤ hits * gaussianLimit r n := by exact Nat.zero_le _) :
    Measured r (p.prepend l ticks hits tests fee) := by
  obtain ⟨pairs,contacts,work⟩ := m
  simp only [Measured,Trace.prepend,Nat.succ_mul p.runs,add_mul]
  exact ⟨by omega,by omega,Nat.add_le_add pay work⟩

end UMP.HI.Adaptive
