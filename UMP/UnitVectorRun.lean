import UMP.UnitVectorLevels

/-! # Full driver with an indexed top class and indexed source bits -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

namespace Frame
variable (f : Frame F U X (Fin b))

def execute (k : ℕ) (qs : List (Fin b × Fin b)) (A : Matrix U U F) :=
  let m := f.init A
  let u := f.refresh m f.empty
  let z := Direct.begin f.driver qs (f.pack m,u.1) f.start
  let out : Run (Fin b) f.S f.T f.M :=
    ⟨f.view z.1.table.1,z.1.state,z.1.pivots,z.1.visits⟩
  let j := out.pivots.length
  (out,10000*ticks j*(1+k+f.volume+qs.length+(u.2+z.2.1)+j)+z.2.2)

theorem execute_eq (k : ℕ) (qs : List (Fin b × Fin b)) (A : Matrix U U F) :
    f.execute k qs A = f.sweep k qs A := by
  simp only [execute,begin_eq,sweep]

theorem execute_rewrap (e : W ≃ f.W) (k : ℕ) (qs : List (Fin b × Fin b))
    (A : Matrix U U F) :
    (f.rewrap e).execute k qs A = f.execute k qs A := by
  rw [execute_eq,execute_eq,sweep_eq]
end Frame

end UMP.UnitBand.Direct
