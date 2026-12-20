import UMP.UnitWriteCost

/-! # Summing the rectangular updates over all adjacent levels -/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))
variable {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (ix : ∀ j, B j → Fin (Fintype.card (B j)))
variable {C δ : ℝ} {r : ℕ}

theorem cost_pos (pos : 0 < C) (r t : ℕ) : 0 ≤ factor C δ r t := by
  unfold factor multiple
  positivity

theorem tariffs_total (rate : Rate seed hq C δ) (pos : 0 < C)
    (rows : Covers B o) (inj : ∀ j, Function.Injective (ix j)) (k : ℕ)
    (m : (build F B x y o k).M) (ps : List (Path (B k) (build F B x y o k).T))
    (hr : 2*ps.length ≤ r) (fit : fits B k ps.length) :
    (tariffs F B x y o seed hq ix k ((staged F B x y o k).pack m) ps : ℝ) ≤
      10*ps.length + factor C δ r ps.length * bill B k := by
  induction k with
  | zero =>
    rw [tariffs_zero,Nat.cast_mul,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (mul_nonneg (cost_pos pos _ _) (by positivity))
  | succ k ih =>
    have recu := ih m.2 (ps.map Prod.snd) (by erw [List.length_map]; exact hr) (by
      erw [List.length_map]
      exact fits_pre fit)
    erw [List.length_map] at recu
    obtain ⟨a,b⟩ := dims fit
    have one := panel_le rate pos (rows k).2 (rows (k+1)).2
      (rows.length k) (rows.length (k+1)) (inj k) (inj (k+1)) m.1 ps hr a b
    rw [tariffs_step,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,bill_step,
      Nat.cast_add,mul_add]
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add recu one) (le_of_eq ?_))
    · exact (add_right_comm _ _ _).trans (add_comm _ _)
    · exact add_assoc _ _ _

end UMP.UnitBand
