import UMP.UnitDirectFrame

/-! # Comparison with the indexed stack after erasing proof data -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

open Arrays
variable (w : ℕ → ℕ) (x : ∀ k, Rows w k → U) (y : ∀ k, Rows w (k+1) → U)
    {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)

def index (k : ℕ) (i : Rows w k) : Fin (Fintype.card (Rows w k)) :=
  Fin.cast (Fintype.card_fin _).symm i

theorem commit_cast {m l : ℕ} (ha : a = m) (hb : b = l) :
    Buffer.indexedCommit R hq (List.finRange a) (List.finRange b) (Fin.cast ha) (Fin.cast hb) =
      Buffer.indexedCommit R hq (List.finRange a) (List.finRange b) id id := by
  subst m l
  rfl

theorem commit_fin (k : ℕ) :
    Buffer.indexedCommit R hq (order w k) (order w (k+1)) (index w k) (index w (k+1)) =
      Buffer.indexedCommit R hq (List.finRange (w k)) (List.finRange (w (k+1))) id id :=
  commit_cast R hq (Fintype.card_fin _).symm (Fintype.card_fin _).symm

def levels : (k : ℕ) → Frame F U (Rows w 0) (Rows w k)
  | 0 => source F (x 0)
  | k+1 => raise R hq (levels k) k (x k) (y k)

/-- Projection of the analysis stack. Used on the proof side only. -/
def project (k : ℕ) : Frame F U (Rows w 0) (Rows w k) :=
  let z := build F (Rows w) x y (order w) k
  let t := staged F (Rows w) x y (order w) k
  let h := cursors F (Rows w) x y (order w) k
  ⟨z.S,z.T,z.M,t.Store,h.H,z.d.init,h.empty,
    (fun A => Arrays.init F w x y A k),t.pack,
    UnitBand.view F (Rows w) x y (order w) k,
    UnitBand.write F (Rows w) x y (order w) R hq (index w) k,
    Arrays.refresh F w x y k,lit F (Rows w) x y (order w) k,
    UnitBand.ask F (Rows w) x y (order w) k,z.grid,z.mask,bill (Rows w) k⟩

theorem bill_zero : bill (Rows w) 0 = 2*w 0 := by simp [bill,Rows]

theorem bill_succ (k : ℕ) : bill (Rows w) (k+1) =
    bill (Rows w) k + 2*w (k+1)*(5*w k+1) := by
  unfold bill
  rw [Fin.sum_univ_castSucc,← Nat.add_assoc]
  simp [Rows]

end UMP.UnitBand.Direct
