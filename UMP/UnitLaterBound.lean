import UMP.UnitLaterLoop
import UMP.UnitRestoreAll

/-! # Combining the loop work with the restoration bound -/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)
open HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static.Stream.Prune
open HI.Face.Stair.Logged.Compact
open Real

noncomputable def coefficient : ℝ := 10000000000

theorem panel (pos : 0 < C) (δ : ℝ) (n r : ℕ) :
    ceilingFee C δ n r ≤ coefficient * Carry.perPanel n r C δ := by
  have x : 0 ≤ C*(4*(r:ℝ))^δ := by positivity
  unfold ceilingFee coefficient rootPrice Carry.perPanel
  linarith only [show 0 ≤ (n:ℝ)*r by positivity,
    mul_nonneg x (show 0 ≤ (n:ℝ)*r by positivity)]

theorem tail_bound (pos : 0 < C) (δ : ℝ) (hn : 0 < n) (hr : 0 < r) :
    (terminal 0 n r:ℝ) ≤ ceilingFee C δ n r * (2*√(r:ℝ)*Cost.logFactor r) := by
  have nr : (1:ℝ) ≤ n*r := by exact_mod_cast Nat.mul_pos hn hr
  have small : (↑(10+unitFee n r 0):ℝ) ≤ ceilingFee C δ n r := by
    unfold unitFee ceilingFee
    push_cast
    linarith only [nr,rootPrice_pos pos δ n r]
  have layer : (↑(r.sqrt+1):ℝ) ≤ 2*√(r:ℝ)*Cost.logFactor r := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (Cost.logFactor_ge_one hr))
    push_cast
    linarith only [Real.nat_sqrt_le_real_sqrt (a := r),
      Real.one_le_sqrt.mpr (show (1:ℝ) ≤ r by exact_mod_cast hr)]
  refine le_trans ?_ (mul_le_mul small layer (by positivity) (ceiling_nonneg pos _ _ _))
  unfold terminal
  exact_mod_cast (show 10+unitFee n r 0*(r.sqrt+1) ≤
    (10+unitFee n r 0)*(r.sqrt+1) by rw [Nat.add_mul 10]; omega)

/-- Each of the at most floor(√r) short rounds pays one width fee.
The long loop pays at most floor(√r)+1 fees, including its final miss.
No root multiplier is applied to either amount. -/
theorem width_bound (m n : ℕ) (hr : 0 < r) {j : ℕ} (hj : j ≤ r.sqrt) :
    (terminal m n r:ℝ) + widthFee m n r * j ≤
      (terminal 0 n r:ℝ) + 7000000*(m:ℝ)*n*r*√(r:ℝ) := by
  have base : 0 ≤ (m:ℝ)*n*r := by positivity
  have root := Real.nat_sqrt_le_real_sqrt (a := r)
  have one := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have short := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ) |>.mpr hj).trans root) base
  have long := mul_le_mul_of_nonneg_left root base
  have final := mul_le_mul_of_nonneg_left one base
  unfold terminal unitFee widthFee
  push_cast
  linarith only [short,long,final,base]

noncomputable def total (C δ : ℝ) (m n r : ℕ) :=
  (3*coefficient * Carry.longCost n r C δ + 7000000*(m:ℝ)*n*r*√(r:ℝ)) +
    (allowance n r (12*C+560) δ * (5*√(r:ℝ)*Cost.logFactor r) + 13*Carry.longCost n r C δ)

theorem short_budget (pos : 0 < C) (hn : 0 < n) (hr : 0 < r)
    {l : List Charge} (cap : multipliers l ≤ 3*√(r:ℝ)*Cost.logFactor r)
    (count : l.length ≤ r.sqrt) :
    (terminal m n r:ℝ) + ceilingFee C δ n r * multipliers l + widthFee m n r * l.length ≤
      3*coefficient * Carry.longCost n r C δ + 7000000*(m:ℝ)*n*r*√(r:ℝ) := by
  have z := ceiling_nonneg pos δ n r
  have h := tail_bound pos δ hn hr
  have b := mul_le_mul_of_nonneg_left cap z
  have hl := zero_le_one.trans (Cost.logFactor_ge_one hr)
  have p := mul_le_mul_of_nonneg_right (panel pos δ n r)
    (show (0:ℝ) ≤ √(r:ℝ)*Cost.logFactor r by positivity)
  have e := mul_nonneg z (show (0:ℝ) ≤ √(r:ℝ)*Cost.logFactor r by positivity)
  unfold Carry.longCost
  linarith only [h,b,p,e,width_bound m n hr count]

theorem optimal (rate : Rate seed hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let p := loop seed hq f a T
    Optimal A p.1 ∧ (p.2:ℝ) ≤ total C δ m n r := by
  obtain ⟨sel,bill⟩ := loop_spec seed hq rate pos hd ad h good cap rd lo size
  obtain ⟨opt,repair⟩ := scalarLoop_repair seed hq rate pos hd ad h good rd lo size
  obtain ⟨_,_,_,_,l,path,_,meter⟩ := scalarLoop_spec seed hq rate pos hd ad h good rd lo size
  have len : l.length ≤ r := by have := path.capacity; omega
  have le := multipliers_le meter ad.1 len (path.deficit (comparison A))
  have hn : 0 < n := by have := dim ad; have := ad.1; omega
  have count := congrArg List.length meter.layers
  rw [List.length_map,List.length_range'] at count
  have rounds : f ≤ r.sqrt := by
    have := (short_openings r).trans (Cost.short_card_sqrt r)
    omega
  exact ⟨sel.symm ▸ opt,bill.trans
    (add_le_add (short_budget pos hn ad.1 le (count.le.trans rounds)) repair)⟩

end UMP.UnitLater
