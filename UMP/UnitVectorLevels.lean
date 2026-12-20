import UMP.UnitVectorSource

/-! # Lift the vector representation through all delayed panels -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

open Arrays
variable [Field F] [DecidableEq F] {q d : ℕ}
    (w : ℕ → ℕ) (x : ∀ k, Rows w k → U) (y : ∀ k, Rows w (k+1) → U)
    (R : Rect.Seed F q d) (hq : 2 ≤ q)

theorem lifted (t : Frame F U X (Fin a)) (e : W ≃ t.W) (k : ℕ)
    (x : Fin a → U) (y : Fin b → U) :
    raise R hq (t.rewrap e) k x y =
    (raise R hq t k x y).rewrap
      (Equiv.prodCongr (Equiv.refl (Buffer (Fin a) (Fin b) F)) e) := rfl

def layers : (k : ℕ) → Frame F U (Rows w 0) (Rows w k)
  | 0 => raw F (x 0)
  | k+1 => raise R hq (layers k) k (x k) (y k)

theorem layers_eq (k : ℕ) :
    ∃ (W : Type) (e : W ≃ (levels w x y R hq k).W),
      layers w x y R hq k = (levels w x y R hq k).rewrap e := by
  induction k with
  | zero => exact ⟨_,arrayEquiv Bool _,raw_eq _ _⟩
  | succ k ih =>
    obtain ⟨D,e,eq⟩ := ih
    rw [layers,eq,lifted,levels]
    exact ⟨_,_,rfl⟩

end UMP.UnitBand.Direct
