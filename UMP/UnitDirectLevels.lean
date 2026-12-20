import UMP.UnitDirectProject

/-! # Compiling the stack to the numerical frames by depth -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

open Arrays
variable (w : ℕ → ℕ) (x : ∀ k, Rows w k → U) (y : ∀ k, Rows w (k+1) → U)
    {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)

theorem levels_eq (k : ℕ) : levels w x y R hq k = project w x y R hq k := by
  induction k with
  | zero =>
    dsimp only [project]
    rw [bill_zero]
    rfl
  | succ k ih =>
    rw [levels,ih]
    simp only [project,raise,UnitBand.write,commit_fin,query_eq,bill_succ]
    rfl

end UMP.UnitBand.Direct
