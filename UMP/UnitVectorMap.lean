import UMP.UnitVectorWalk

/-! # Transport a run by changing only its physical buffer representation -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

def mapped (f : W → M) (u : Run R S T W × ℕ × ℕ) : Run R S T M × ℕ × ℕ :=
  (⟨f u.1.table,u.1.state,u.1.pivots,u.1.visits⟩,u.2)

structure Projects (c : Kit R S T W) (d : Kit R S T M) (f : W → M) : Prop where
  live : ∀ w, d.live (f w) = c.live w
  ask : ∀ w, d.ask (f w) = c.ask w
  advance : ∀ w i j t, d.advance (f w) i j t =
    (f (c.advance w i j t).1,(c.advance w i j t).2)

namespace Projects
variable [DecidableEq R] {c : Kit R S T W} {d : Kit R S T M} {f : W → M}
    (h : Projects c d f)
include h

theorem proceed (l : List (R × R)) (w : W) (on : R → Bool) (q : Ask R S T)
    (s : Registry R S) :
    d.proceed l (f w) on q s = mapped f (c.proceed l w on q s) := by
  induction l generalizing w on q s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    simp only [Kit.proceed,h.advance,h.live,h.ask,ih]
    cases (openOne on q i j s).1.out <;> rfl

theorem walk (l : List (R × R)) (w : W) (s : Registry R S) :
    d.walk l (f w) s = mapped f (c.walk l w s) := by
  rw [Kit.walk,Kit.walk,h.live,h.ask,h.proceed]
end Projects

end UMP.UnitBand.Direct
