import UMP.UnitRefresh

/-!
# Amortizing all persistent cursor reads

The initial potential is the total number of panel cells. A refresh
can additionally test one live row per upper column. Each accepted
path uses two different rows on every side of every panel.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))

def Covers := ∀ j, (o j).Nodup ∧ ∀ u, u ∈ o j

variable {B o} {t k : ℕ}

theorem Covers.length (rows : Covers B o) (i : ℕ) :
    (o i).length = Fintype.card (B i) := by
  rw [← List.toFinset_card_of_nodup (rows i).1,show (o i).toFinset = univ from
    Finset.eq_univ_iff_forall.mpr fun u => List.mem_toFinset.mpr ((rows i).2 u),card_univ]

omit [∀ j, DecidableEq (B j)] in
theorem fits_pre (h : fits B (k+1) t) : fits B k t := fun i => h i.castSucc

omit [∀ j, DecidableEq (B j)] in
theorem dims (h : fits B (k+1) t) :
    2*t ≤ Fintype.card (B k) ∧ 2*t ≤ Fintype.card (B (k+1)) :=
  le_min_iff.mp (h (Fin.last k))

omit [∀ j, DecidableEq (B j)] in
theorem bill_step (B : ℕ → Type) [∀ j, Fintype (B j)] (k : ℕ) :
    bill B (k+1) = bill B k + 2*Fintype.card (B (k+1))*(5*Fintype.card (B k)+1) := by
  rw [bill,bill,Fin.sum_univ_castSucc,← Nat.add_assoc]
  rfl

private theorem portion {a b t : ℕ} (h : 2*t ≤ a) (g : 2*t ≤ b) :
    (1+2*b)*(t+1)+b*a ≤ 1+2*b*(5*a+1) := by
  by_cases z : t = 0
  · subst t; nlinarith
  nlinarith [Nat.mul_le_mul_left b h,Nat.le_mul_of_pos_right t (show 0 < b by omega)]

theorem refresh_total (rows : Covers B o) (h : fits B k t) :
    overhead B o k * (t+1) + balance F B x y o k (cursors F B x y o k).empty ≤
      1 + t + k + bill B k := by
  induction k with
  | zero =>
    simp only [overhead,balance,one_mul,bill]
    omega
  | succ k ih =>
    have a := ih (fits_pre h)
    obtain ⟨lo,hi⟩ := dims h
    have p := portion lo hi
    have eq : balance F B x y o (k+1) (cursors F B x y o (k+1)).empty =
        balance F B x y o k (cursors F B x y o k).empty +
          Fintype.card (B (k+1))*Fintype.card (B k) := by
      change _ + ((o (k+1)).map fun _ => (o k).length).sum = _
      simp [rows.length]
      rfl
    rw [eq,bill_step,overhead,Nat.add_mul,rows.length]
    omega

omit [∀ j, DecidableEq (B j)] in
theorem bill_covers : 2*Fintype.card (B k) ≤ bill B k := by
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    rw [bill_step]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_left _ _)

end UMP.UnitBand
