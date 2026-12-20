import UMP.UnitTowerWrite

/-! # Total charge of all flushes on the selected list of paths -/
namespace UMP.UnitBand
open Root Root.UnitStep.Stack Root.UnitStep.Stack.Tower Real
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

noncomputable def multiple (t : ℕ) : ℝ := √(1+(t:ℝ))
noncomputable def factor (C δ : ℝ) (r t : ℕ) : ℝ := (20000+54*C*(4*(r:ℝ))^δ)*multiple t

theorem one_le (t : ℕ) : 1 ≤ multiple t := by
  rw [multiple,Real.one_le_sqrt]
  simp

private theorem cap {t a b : ℕ} (lo : 2*t ≤ a) (hi : 2*t ≤ b) :
    (a+b+a+b+1)*t ≤ 3*(a*b) ∧ t ≤ a*b := by
  have h : t ≤ a*b := by
    by_cases e : t = 0
    · omega
    exact le_trans (show t ≤ a by omega) (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨by nlinarith [Nat.mul_le_mul_left a hi,Nat.mul_le_mul_right b lo],h⟩

private theorem number {r t a b price work : ℕ} {C δ : ℝ} (pos : 0 < C)
    (lo : 2*t ≤ a) (hi : 2*t ≤ b)
    (prod : (work:ℝ) ≤ 18*C*(4*(r:ℝ))^δ*multiple t*(↑(a*b):ℝ))
    (fee : (price:ℝ) ≤
      (5000*(↑(a+b+a+b+1):ℝ)*t+2000*(↑(a*b):ℝ))*multiple t + 3*(work:ℝ)) :
    (price:ℝ) + 20*t ≤ factor C δ r t * (↑(2*b*(5*a+1)):ℝ) := by
  obtain ⟨u,v⟩ := cap lo hi
  have m := one_le t
  have h : 0 ≤ multiple t := by linarith
  have e : 0 ≤ factor C δ r t := by unfold factor; positivity
  refine le_trans (b := factor C δ r t * (↑(a*b):ℝ)) ?_
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by nlinarith)) e)
  have x := (Nat.cast_le (α:=ℝ)).mpr u
  have y := (Nat.cast_le (α:=ℝ)).mpr v
  push_cast at prod fee x y ⊢
  unfold factor
  linarith only [prod,fee,mul_le_mul_of_nonneg_right x h,y,
    mul_le_mul_of_nonneg_left m (show 0 ≤ (a:ℝ)*b by positivity),
    show 0 ≤ (a:ℝ)*b by positivity]

variable {F : Type} [Field F] [DecidableEq F] {q h r : ℕ} {C δ : ℝ}
    {seed : Rect.Seed F q h} {hq : 2 ≤ q} {R J T : Type} [DecidableEq R] [DecidableEq J]

theorem panel_le (rate : Rate seed hq C δ) (pos : 0 < C)
    {xs : List R} {ys : List J} (hx : ∀ u, u ∈ xs) (hy : ∀ v, v ∈ ys)
    {a b : ℕ} (ea : xs.length = a) (eb : ys.length = b)
    {kx : R → Fin a} {ky : J → Fin b}
    (ix : Function.Injective kx) (iy : Function.Injective ky)
    (A : J → R → F) (ps : List (Path J (Path R T)))
    (hr : 2*ps.length ≤ r) (lo : 2*ps.length ≤ a) (hi : 2*ps.length ≤ b) :
    (Buffer.commitFees seed hq xs ys kx ky (Buffer.start A) ps:ℝ)+20*ps.length ≤
      factor C δ r ps.length * (↑(2*b*(5*a+1)):ℝ) := by
  subst a b
  exact number pos lo hi (Buffer.work_le rate pos xs ys hr lo hi
    (Buffer.journal_start xs ys A ps))
    (Buffer.indexed_sequence_le seed hq xs ys kx ky hx hy ix iy A ps)

end UMP.UnitBand
