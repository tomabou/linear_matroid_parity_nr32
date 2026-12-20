import UMP.ShellVisible

/-!
# Signed transport under local reordering

A local support can have different slot numbers in two global tests.
The determinant sign used below is common to all visible coordinates of
the wall, including when every coordinate vanishes.
-/
namespace UMP.Shell.Border
open Matrix

variable {C D F : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Field F] (A : Matrix (Option C) C F) (e : Option D ≃ Option C) (f : D ≃ C)

def orderSign (F : Type*) [Field F] : Fˣ :=
  Units.map (Int.castRingHom F).toMonoidHom
    (Equiv.Perm.sign ((Equiv.optionCongr f).symm.trans e))

omit [Fintype C] [Fintype D] in
theorem complete_reorder (i : Option D) :
    complete (A.submatrix e f) (Pi.single i 1) =
      (complete A (Pi.single (e i) 1)).reindex e.symm (Equiv.optionCongr f).symm := by
  ext j k
  cases k <;> simp [complete,Pi.single_apply]

theorem cofactor_reorder (i : Option D) :
    cofactor (A.submatrix e f) i = (orderSign e f F : F) * cofactor A (e i) := by
  rw [← dotProduct_single_one (cofactor (A.submatrix e f)) i,complete_test,complete_reorder,
    det_reindex,← complete_test,dotProduct_single_one]
  rfl

theorem visible_reorder (p : Option C → Bool) :
    visible (A.submatrix e f) (p ∘ e) =
      orderSign e f F • (visible A p ∘ e) := by
  funext i
  change project _ _ _ = (orderSign e f F : F) * visible A p (e i)
  simp [visible,project,cofactor_reorder]


variable {E : Type*} [DecidableEq E]

/-- Scatter the projected cofactor into a fixed space of original
coordinates. The formula permits repeated names, although many
applications have an injective placement. -/
noncomputable def scatter (p : Option C → Bool) (name : Option C → E) (x : E) : F :=
  ∑ i, if x = name i then visible A p i else 0

theorem scatter_reorder (p : Option C → Bool) (name : Option C → E) :
    scatter (A.submatrix e f) (p ∘ e) (name ∘ e) =
      orderSign e f F • scatter A p name := by
  funext x
  change _ = (orderSign e f F : F) * _
  unfold scatter
  rw [← Equiv.sum_comp e (fun i => if x = name i then visible A p i else 0),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [visible_reorder]
  by_cases ne : x = name (e i) <;> simp [ne]
  rfl

end UMP.Shell.Border
