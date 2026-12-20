import UMP.UnitModel
import UMP.UnitTriScalar

/-! # Exact scalar-language expansions of the pivot determinant and ratios -/

namespace UMP.Root.UnitStep.Stack.Buffer.Gather
open UnitCost
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def det : Code F (Pair F × Pair F) F :=
  .pipe (.both
    (.pipe (.both (.pipe .fst .fst) (.pipe .snd .snd)) .mul)
    (.pipe (.both (.pipe .snd .fst) (.pipe .fst .snd)) .mul)) .sub

def ratios : Code F ((Pair F × Pair F) × (F × Pair F)) (Pair F) :=
  let d := (Code.pipe .snd .fst : Code F ((Pair F × Pair F) × (F × Pair F)) F)
  let e := (Code.pipe .fst .fst : Code F ((Pair F × Pair F) × (F × Pair F)) (Pair F))
  let f := (Code.pipe .fst .snd : Code F ((Pair F × Pair F) × (F × Pair F)) (Pair F))
  let i := (Code.pipe .snd .snd : Code F ((Pair F × Pair F) × (F × Pair F)) (Pair F))
  .branch (.pipe d .isZero) (.both (.scalar 0) (.scalar 0))
    (.both (.pipe (.both (.pipe (.both i f) det) d) .div)
           (.pipe (.both (.pipe (.both e i) det) d) .div))

def closed {X Y : Type} (p : Code F X Y) (x : X) :=
  p.run (0 : PairMatrix F 0 0) x

theorem det_run (A : PairMatrix F r n) (x y : Pair F) :
    det.run A (x,y) = closedDet (x,y) := by
  simp only [closedDet,det,Code.run]

theorem ratios_run (A : PairMatrix F r n) (x y z : Pair F) (d : F) :
    ratios.run A ((x,y),d,z) = closedRatios ((x,y),d,z) := by
  by_cases h : d = 0 <;> simp [closedRatios,ratios,Code.run,h,det_run]
  omega

theorem det_spec (x y : Pair F) :
    closed det (x,y) = (x.1*y.2 - y.1*x.2,21) := by
  rw [closed,det_run,closedDet_spec]

theorem ratios_spec (x y z : Pair F) (d : F) :
    let u := closed ratios ((x,y),d,z)
    u.1 = ((z.1*y.2-y.1*z.2)/d,(x.1*z.2-z.1*x.2)/d) ∧ u.2 ≤ 96 := by
  rw [closed,ratios_run]
  exact closedRatios_spec x y z d

end UMP.Root.UnitStep.Stack.Buffer.Gather
