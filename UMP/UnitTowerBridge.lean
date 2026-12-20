import UMP.UnitTowerMap
import UMP.RootVisitsMeter

/-! # Coupling numbered towers to their specifications -/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Finset
set_option synthInstance.maxSize 4096

variable {F U : Type} [Field F] [DecidableEq F]
    {B : ℕ → Type} [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    {x : ∀ j, B j → U} {y : ∀ j, B (j+1) → U}
    {o : ∀ j, List (B j)} {k : ℕ}
variable {U' : Type} {B' : ℕ → Type} [∀ j, DecidableEq (B' j)] [∀ j, Fintype (B' j)]
    {x' : ∀ j, B' j → U'} {y' : ∀ j, B' (j+1) → U'}
    {o' : ∀ j, List (B' j)} {H : U → U' → Prop}
    {A : Matrix U U F} {A' : Matrix U' U' F}

def bridge (e : ∀ i, B i ≃ B' i)
    (hx : ∀ i t, H (x i t) (x' i (e i t)))
    (hy : ∀ i t, H (y i t) (y' i (e (i+1) t)))
    (a : ∀ i r c, A (x i r) (y i c) = A' (x' i (e i r)) (y' i (e (i+1) c)))
    (ord : ∀ i, (o i).map (e i) = o' i) (k : ℕ) :
    Bridge (e 0) (e k) H A A' (Tower.build F B x y o k) (Tower.build F B' x' y' o' k) := by
  induction k with
  | zero => exact Bridge.first A A' (e 0) (hx 0)
  | succ i ih => exact ih.more i (e (i+1)) (hx i) (hy i) (a i) (ord i)

omit [∀ j, DecidableEq (B j)] [∀ j, DecidableEq (B' j)] in
theorem bill_eq (e : ∀ i, B i ≃ B' i) (k : ℕ) : Tower.bill B k = Tower.bill B' k := by
  simp only [Tower.bill,Fintype.card_congr (e _)]

end UMP.UnitBand
