import UMP.RectSeed
import UMP.RectTiles
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-!
# The rectangular multiplication input from §1.2

The only imported tensor bound used here is the exact integer witness
theorem. Its strictly sub-threshold finite table is chosen before all sizes.
-/

namespace UMP.Rect
open OAI.LinearAlgebra.MatrixExponent

/-- Uniform rectangular multiplication at every positive slack over every
commutative ring. The program, output equation and charge are in `Uniform`. -/
theorem uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    Uniform F δ := by
  apply uniform_of_witness F hδ
  have hs : Rectangle.U 2 2 1 < 2 * (2 + δ) := by rw [narrow_benchmark]; linarith
  exact Integral.witness (by norm_num) (by norm_num) (by norm_num) hs

end UMP.Rect
