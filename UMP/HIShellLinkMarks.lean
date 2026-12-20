import UMP.HIShellLinkProbe

/-! # Reusing the two signed cofactors for arbitrary crossing marks

Masks may remove any subset of actual crossing contacts. This never
creates a new matching, so the original cut profile is still sufficient.
The original portal may itself be masked out.
-/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def mark (M : Matrix I I F) (R C : Finset I) (Z : Matrix I I F) :=
  Matrix.of fun i j => if i ∈ R ∧ j ∉ C then Z i j * M i j else M i j

omit [Fintype I] in
theorem Exits.marked (h : Exits M R C X) (Z : Matrix I I F) :
    Exits (mark M R C Z) R C X := by
  intro τ ne
  apply h τ
  intro i eq
  exact ne i (by simp [mark,eq])

omit [Fintype I] in
theorem mark_outside (M Z : Matrix I I F) (R C : Finset I) (σ : Equiv.Perm I) :
    outside (mark M R C Z) R C σ = outside M R C σ := by
  ext i j
  by_cases m : i ∈ R <;> simp [outside,mark,m]

theorem mark_terminal {q : I} (a : Through R C X σ q) (M Z : Matrix I I F) :
    terminal (inside (mark M R C Z) R σ) (σ q) X = terminal (inside M R σ) (σ q) X := by
  apply sum_congr rfl
  intro x _
  unfold coefficient
  congr 2
  ext i j
  by_cases t : j = σ q
  · subst j
    simp
  by_cases m : j ∈ R
  · have ne : σ.symm j ≠ q := fun e => t ((σ.apply_symm_apply j).symm.trans (congrArg σ e))
    have c : σ.symm j ∈ C := (a.2.2.2 _ ne).mp (by simpa using m)
    simp [t,inside,mark,c]
  · simp [t,inside,m]

theorem marked_probe (h : Exits M R C X) (sub : X ⊆ R) {q : I}
    (a : Through R C X σ q) (Z : Matrix I I F) :
    (mark M R C Z).det = query (mark M R C Z) C (outside M R C σ) (σ q)
      (terminal (inside M R σ) (σ q) X) := by
  rw [collapse_det (h.marked Z) sub a,← query_apply,mark_terminal a,mark_outside]

end UMP.Shell.Contact
