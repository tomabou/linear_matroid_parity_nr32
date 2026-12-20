import UMP.UnitDirectLevels

/-! # One concrete execution, using only the layer lengths and the two endpoint arrays -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

namespace Frame

variable (f : Frame F U X J)

def driver : Kit J f.S f.T (f.W × f.H) where
  live m := f.live (f.view m.1) m.2
  ask m := f.ask (f.view m.1) m.2
  advance m i j p :=
    let a := f.update m.1 i j p
    let b := f.refresh (f.view a.1) m.2
    ((a.1,b.1),b.2,a.2)

def sweep [DecidableEq J] (k : ℕ) (qs : List (J × J)) (A : Matrix U U F) :=
  let m := f.init A
  let u := f.refresh m f.empty
  let z := f.driver.walk qs (f.pack m,u.1) (id,f.start)
  let out : Run J f.S f.T f.M :=
    ⟨f.view z.1.table.1,z.1.state,z.1.pivots,z.1.visits⟩
  let j := out.pivots.length
  (out,10000*ticks j*(1+k+f.volume+qs.length+(u.2+z.2.1)+j)+z.2.2)

end Frame
open Arrays
variable (w : ℕ → ℕ) (x : ∀ k, Rows w k → U) (y : ∀ k, Rows w (k+1) → U)
    {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)

theorem projected (k : ℕ) (qs : List (Rows w k × Rows w k)) (A : Matrix U U F) :
    (project w x y R hq k).sweep k qs A =
      Arrays.sweep F w x y R hq (index w) k qs A := rfl

end UMP.UnitBand.Direct
