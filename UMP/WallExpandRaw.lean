import UMP.WallExpand
import UMP.HIShellPort
import UMP.ShellBandProbe

/-! # Entries of the physical alternating test

The only new entries are oriented private units. A zero diagonal is
proved separately from skew symmetry, also in characteristic two.
The only row and column depending on the external test remain the
probe's own row and column.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan
open Dictionary Config Cover Finset Augment Peel Reverse Matrix Face.Stair
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ}
variable (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (xs : List (Pair n r N F))
    (B : Matrix (Address xs Bool) (Address xs Bool) F)

theorem installPin_skew (sk : ∀ u v, B u v = -B v u) (u v : Address xs Bool) :
    installPin s Z t j H xs B u v = -installPin s Z t j H xs B v u := by
  have not_start (x : Address xs Bool) (p : pin s Z t j H xs x = true) :
      x ≠ .inr (.inr false) := by
    rintro rfl
    contradiction
  by_cases pu : pin s Z t j H xs u = true
  · by_cases pv : pin s Z t j H xs v = true
    · simp [installPin,pu,pv,not_start u pu,not_start v pv]
    · simp [installPin,pu,pv,neg_ite]
  · by_cases pv : pin s Z t j H xs v = true
    · simp [installPin,pu,pv,neg_ite]
    · simp only [installPin,of_apply,ite_eq_right pu,ite_eq_right pv]
      exact sk _ _

theorem physical_skew (sk : ∀ u v, B u v = -B v u)
    (x y : V (Fin xs.length) Bool) :
    physical s Z t j H xs B x y = -physical s Z t j H xs B y x := by
  have no (u v : V (Fin xs.length) Bool) (lv : later (step xs) v = true) :
      forced (owner xs) (step xs) u v = false := by
    rcases v with _|_ <;> rcases u with _|_ <;> first | rfl | contradiction
  by_cases lx : later (step xs) x = true
  · by_cases ly : later (step xs) y = true
    · simp [physical,expanded,lx,ly,no _ _ lx,no _ _ ly]
    · simp [physical,expanded,lx,ly,neg_ite]
  · by_cases ly : later (step xs) y = true
    · simp [physical,expanded,lx,ly,neg_ite]
    · simp only [physical,expanded,of_apply,ite_eq_right lx,ite_eq_right ly]
      exact installPin_skew _ _ _ _ _ _ _ sk _ _

theorem physical_diag (diag : ∀ u, B u u = 0)
    (x : V (Fin xs.length) Bool) : physical s Z t j H xs B x x = 0 := by
  have pin_diag (u : Address xs Bool) : installPin s Z t j H xs B u u = 0 := by
    by_cases pu : pin s Z t j H xs u = true
    · have ne : u ≠ .inr (.inr false) := by
        rintro rfl
        contradiction
      simp [installPin,pu,ne]
    · simp [installPin,pu,diag]
  have no : forced (owner xs) (step xs) x x = false := by
    rcases x with _|_ <;> rfl
  simp only [physical,expanded,of_apply,no,Bool.false_eq_true,ite_false,pin_diag,ite_self]

theorem physical_alt (sk : ∀ u v, B u v = -B v u) (diag : ∀ u, B u u = 0) :
    Alt (physical s Z t j H xs B) := by
  intro v
  simp only [dotProduct,mulVec,Finset.mul_sum]
  rw [← sum_product']
  refine sum_involution (fun ij _ => Prod.swap ij) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,l⟩ _
    dsimp
    rw [physical_skew s Z t j H xs B sk i l]
    ring
  · rintro ⟨i,l⟩ _ nz e
    have eq : l = i := congrArg Prod.fst e
    simp [eq,physical_diag s Z t j H xs B diag] at nz

theorem physical_same (D : Matrix (Address xs Bool) (Address xs Bool) F)
    (same : ∀ u, u ≠ .inr (.inr true) → ∀ v, v ≠ .inr (.inr true) → B u v = D u v)
    (x : V (Fin xs.length) Bool) (nx : x ≠ Probe.test _)
    (y : V (Fin xs.length) Bool) (ny : y ≠ Probe.test _) :
    physical s Z t j H xs B x y = physical s Z t j H xs D x y := by
  have off (v : V (Fin xs.length) Bool) (ne : v ≠ Probe.test _) :
      Shell.Chain.project (owner xs) v ≠ .inr (.inr true) := by
    rcases v with i|i|(_|_) <;> first | exact (ne rfl).elim | simp [Shell.Chain.project]
  simp only [physical,expanded,installPin,of_apply,same _ (off x nx) _ (off y ny)]

/-- The test row vanishes at private entrances. All other entries are
the original test row restricted to the selected record positions. -/
theorem physical_row (x : V (Fin xs.length) Bool) :
    physical s Z t j H xs B (Probe.test _) x =
      if later (step xs) x || pin s Z t j H xs (Shell.Chain.project (owner xs) x)
      then 0 else B (.inr (.inr true)) (Shell.Chain.project (owner xs) x) := by
  have no : forced (owner xs) (step xs) x (Probe.test (Fin xs.length)) = false := by
    rcases x with _|_ <;> rfl
  have not_later : later (step xs) (Probe.test (Fin xs.length)) = false := rfl
  have point : Shell.Chain.project (owner xs) (Probe.test (Fin xs.length)) = .inr (.inr true) := rfl
  simp only [physical,expanded,of_apply,no,not_later,Bool.false_eq_true,ite_false,
    installPin,point,pin]
  cases later (step xs) x <;> simp

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
