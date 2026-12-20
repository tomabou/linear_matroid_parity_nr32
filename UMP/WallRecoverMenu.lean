import UMP.WallRecoverPages
import UMP.WallRecoverScatter

/-! # Share one forward tape and all retained upper layers over a wall

For the last requested length l we need l lower stages at most and
exactly p+l-(h+1) upper transitions when the wall reaches the middle.
The extra branches make the read functions total on arbitrary indices. -/
namespace UMP.Shell.Chain.Probe.Sweep
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f l : ℕ}

section
variable (M g h p l)

def lower :=
  let buckets := Scatter.index g p h l
  let ids := Scatter.ids buckets p h l
  let history := (forward M g ids p l).history
  fun n => if n ≤ l then history.drop (l-n) else (forward M g (indexed g) p n).history

theorem lower_eq : lower M g h p l = leftRows M g p := by
  funext n
  dsimp only [lower,leftRows]
  split
  · rw [Scatter.forward_eq le_rfl,history_drop ‹_›]
  · rfl

def shelf :=
  let left := lower M g h p l
  let top := p+l-(h+1)
  let run := makePages M g h p left
  let trace := if h < p+l then run top else []
  (left,fun f =>
    if h < f ∧ f ≤ p+l then trace.drop (top-(f-(h+1))) else run (f-(h+1)))

theorem left_eq : (shelf M g h p l).1 = leftRows M g p := lower_eq M g h p l

end

theorem shelf_eq (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (as : a (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) :
    (shelf M g h p l).2 f = saved M a h p (f-(h+1)) := by
  dsimp only [shelf]
  rw [lower_eq,makePages_eq agree gs as row col]
  split
  · have yes : h < p+l := by omega
    rw [ite_eq_left yes]
    exact record_drop (by omega)
  · rfl

theorem step_range {n : ℕ} (lt : n < p+l-(h+1)) :
    2*h+1-(h+1+n+1)-p ≤ l := by omega

end UMP.Shell.Chain.Probe.Sweep
