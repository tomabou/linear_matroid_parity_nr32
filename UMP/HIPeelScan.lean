import UMP.HIPeelKernel
import UMP.PanelsGaussian

/-! # Numerical rank on the residual columns only -/

namespace UMP.HI.Peel
open Finset Matrix
variable {V F ι : Type} [DecidableEq V] [Field F] {B : V → V → F}
    {R C S : Finset V}

open Panels.Gaussian Submodule Augment

variable [DecidableEq F]

theorem gaussian {p : ℕ} (M : Matrix (Fin p) V F) (js : List V) :
    (scan M js).chosen = js.toFinset ↔ LinearIndepOn F M.col js.toFinset := by
  have h := scan_valid M js
  have sub : (scan M js).chosen ⊆ js.toFinset :=
    fun j hj => List.mem_toFinset.mpr (h.subset j hj)
  constructor
  · intro eq
    rw [← eq]
    exact h.indep
  · intro all
    have eq : span F (M.col '' ↑js.toFinset) = span F (M.col '' ↑(scan M js).chosen) := by
      apply le_antisymm _ (span_mono (Set.image_mono sub))
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change M.col j ∈ span F (M.col '' ↑(scan M js).chosen)
      simpa only [h.zero j (List.mem_toFinset.mp hj),sub_zero] using h.diff (M.col j)
    exact eq_of_subset_of_card_le sub (by rw [← span_card all,eq,span_card h.indep])

def ordered (key : V → ℕ) (inj : Function.Injective key) (S : Finset V) : List V :=
  letI := LinearOrder.lift' key inj
  S.sort (· ≤ ·)

omit [DecidableEq V] in
theorem ordered_size (key : V → ℕ) (inj : Function.Injective key) (S : Finset V) :
    (ordered key inj S).length = S.card := by
  unfold ordered
  exact length_sort _

theorem ordered_set (key : V → ℕ) (inj : Function.Injective key) (S : Finset V) :
    (ordered key inj S).toFinset = S := by
  unfold ordered
  exact sort_toFinset _ _

def solve (key : V → ℕ) (inj : Function.Injective key)
    (B : V → V → F) (R C : Finset V) : Bool × ℕ :=
  let D := rest B R C
  if D = ∅ then (true,0) else
    let rows := ordered key inj R
    let cols := ordered key inj D
    let M := Matrix.of fun i y => B (rows.get i) y
    let out := scan M cols
    (decide (out.chosen = D),out.work)

theorem solve_spec (key : V → ℕ) (inj : Function.Injective key)
    (B : V → V → F) (R C : Finset V) :
    let z := solve key inj B R C
    (z.1 = true ↔ Free B R C) ∧
    z.2 ≤ (rest B R C).card * (2*R.card*R.card + 3*R.card + 1) := by
  simp only [solve]
  rw [← free_rest (B := B) (R := R) (C := C)]
  split
  · next e => simp [e,Free]
  · let rows := ordered key inj R
    let cols := ordered key inj (rest B R C)
    let M := Matrix.of fun i y => B (rows.get i) y
    have enumRows : univ.image rows.get = R := by
      conv => rhs; rw [← ordered_set key inj R]
      ext x
      simp [rows,List.mem_iff_get]
    have enumCols : cols.toFinset = rest B R C := ordered_set _ _ _
    constructor
    · change decide ((scan M cols).chosen = rest B R C) = true ↔ _
      rw [decide_eq_true_eq,free_iff rows.get enumRows,← enumCols]
      exact gaussian M cols
    · have cost := (scan_valid M cols).cost
      simpa only [rows,cols,M,ordered_size] using cost

end UMP.HI.Peel
