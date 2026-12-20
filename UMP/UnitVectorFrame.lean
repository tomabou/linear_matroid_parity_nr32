import UMP.UnitVectorMap

/-! # Frame transport preserves the entire numerical and comparison charge -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

namespace Frame
variable (t : Frame F U X J) (e : W ≃ t.W)

abbrev rewrap : Frame F U X J where
  S := t.S
  T := t.T
  W := W
  M := t.M
  H := t.H
  start := t.start
  empty := t.empty
  init := t.init
  pack m := e.symm (t.pack m)
  view u := t.view (e u)
  update m i j p :=
    let z := t.update (e m) i j p
    (e.symm z.1,z.2)
  refresh := t.refresh
  live := t.live
  ask := t.ask
  grid := t.grid
  mask := t.mask
  volume := t.volume

def forget (u : W × t.H) : t.W × t.H := (e u.1,u.2)

theorem simulation :
    Projects (t.rewrap e).driver t.driver (t.forget e) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro w i j p
  simp only [driver,rewrap,forget,Equiv.apply_symm_apply]

theorem sweep_eq [DecidableEq J] (k : ℕ) (qs : List (J × J)) (A : Matrix U U F) :
    (t.rewrap e).sweep k qs A = t.sweep k qs A := by
  have h := (t.simulation e).walk qs (e.symm (t.pack (t.init A)),
    (t.refresh (t.init A) t.empty).1) (id,t.start)
  dsimp only [forget] at h
  rw [e.apply_symm_apply] at h
  dsimp only [sweep]
  rw [h]
  rfl
end Frame

end UMP.UnitBand.Direct
