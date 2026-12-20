import UMP.UnitVectorFrame

/-! # Store surviving source items in a Boolean vector -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

def arrayEquiv (X : Type) (a : ℕ) : Vector X a ≃ (Fin a → X) where
  toFun := Vector.get
  invFun := Vector.ofFn
  left_inv v := Vector.ofFn_getElem
  right_inv f := by funext i; simp

def removePair (v : Vector Bool a) (i j : Fin a) :=
  (v.set i.val false i.isLt).set j.val false j.isLt

def raw (F : Type) (x : Fin a → U) : Frame F U (Fin a) (Fin a) where
  S := Unit
  T := Unit
  M := Fin a → Bool
  W := Vector Bool a
  H := Unit
  start := ()
  empty := ()
  init _ := Arrays.tab fun _ => true
  pack := Vector.ofFn
  view := Vector.get
  update v i j _ := (removePair v i j,10)
  refresh _ _ := ((),1)
  live m _ := m
  ask m _ := ScanCost.source m
  grid := seedGrid x
  mask := id
  volume := 2*a

theorem removePair_eq : @removePair a = fun v i j =>
    (arrayEquiv Bool a).symm (Function.update (Function.update v.get i false) j false) := by
  funext v i j
  apply (arrayEquiv Bool a).injective
  rw [Equiv.apply_symm_apply]
  change (removePair v i j).get = _
  rw [removePair,updated,updated]

theorem raw_eq (F : Type) (x : Fin a → U) :
    raw F x = (source F x).rewrap (arrayEquiv Bool a) := by
  unfold raw
  rw [removePair_eq]
  rfl

end UMP.UnitBand.Direct
