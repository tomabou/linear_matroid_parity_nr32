import UMP.RootSweepLogs

/-! # Buffered visits and padded tile areas on a single physical sweep -/

namespace UMP.Root.UnitStep.Stack.Tower
open Finset Real UMP.Cost.ChainPanel

variable (B : ℕ → Type) [∀ j, Fintype (B j)] (k t : ℕ)

def footprint := ∑ j : Fin k, Fintype.card (B j.val) * Fintype.card (B (j.val+1))

def products := ∑ j : Fin k, flushArea (Fintype.card (B j.val))
  (Fintype.card (B (j.val+1))) t

def fits : Prop := ∀ j : Fin k,
  2*t ≤ min (Fintype.card (B j.val)) (Fintype.card (B (j.val+1)))

theorem fits_empty (h : fits B k t) (j : Fin k)
    (e : Fintype.card (B j.val) = 0 ∨ Fintype.card (B (j.val+1)) = 0) :
    t = 0 ∧ products B k t = 0 := by
  have := h j
  have ht : t = 0 := by omega
  simp [ht,products,flushArea,after]

theorem gather_le (h : fits B k t) : gatherCost B k * t ≤ 2 * footprint B k := by
  unfold gatherCost footprint
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨lo,hi⟩ := le_min_iff.mp (h j)
  have a := Nat.mul_le_mul_left (Fintype.card (B j.val)) hi
  have c := Nat.mul_le_mul_right (Fintype.card (B (j.val+1))) lo
  nlinarith

theorem products_le (h : fits B k t) :
    products B k t ≤ (after t).flushed * (25 * footprint B k) := by
  unfold products footprint
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨lo,hi⟩ := le_min_iff.mp (h j)
  rw [← Nat.mul_assoc 25]
  exact flushArea_le lo hi

/-- The factor two counts both pending products per pivot. The final
timestamp is charged even if no search ever succeeds. -/
theorem priced (h : fits B k t) (p : ℕ → ℕ) :
    ((reads p t + products B k t : ℕ) : ℝ) ≤
      (5*((∑ i ∈ range (t+1), p i : ℕ) : ℝ) + 50*footprint B k) * √(1+(t:ℝ)) := by
  have rd : (reads p t : ℝ) ≤
      ((∑ i ∈ range (t+1), p i : ℕ) : ℝ) * (5 * √(1+(t:ℝ))) := by
    unfold reads
    rw [Nat.cast_sum,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (read_bound (Nat.le_of_lt_succ (mem_range.mp hi)))
      (by positivity)
  have fl : (products B k t : ℝ) ≤ ((after t).flushed : ℝ) * (25*footprint B k) := by
    exact_mod_cast products_le B k t h
  have fl' := fl.trans (mul_le_mul_of_nonneg_right (flush_bound t) (by positivity))
  rw [Nat.cast_add]
  exact (add_le_add rd fl').trans_eq (by ring)

variable (F : Type) [Field F] [DecidableEq F] {U : Type} [∀ j, DecidableEq (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))
    (qs : List (B k × B k)) (m : (build F B x y order k).M)

def budget :=
  let b := build F B x y order k
  let z := phase b.d qs m
  reads (loadLog F B x y order k qs m) z.pivots.length + products B k z.pivots.length

theorem budget_le (covers : ∀ j, j < k → ∀ u, u ∈ order j) :
    let b := build F B x y order k
    let z := phase b.d qs m
    let mask := ∑ j, ∑ u, (monitor F B x y order k qs m j u).2
    fits B k z.pivots.length ∧
      (budget B k F x y order qs m : ℝ) ≤
        (5*z.visits + 5*mask + 60*footprint B k) * √(1+(z.pivots.length:ℝ)) := by
  intro b z mask
  obtain ⟨⟨K,field,σ,dir,ok,tr,h⟩,limit⟩ := levels F B x y order k covers
  have cap := limit _ _ _ (h.phase qs m).2.1
  have fit : fits B k z.pivots.length :=
    fun j => le_min (cap _ j.isLt.le) (cap _ j.isLt)
  have load : ∑ i ∈ range (z.pivots.length+1), loadLog F B x y order k qs m i ≤
      z.visits + 2*footprint B k + mask := by
    rw [loadLog_sum]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (gather_le B k _ fit)) le_rfl
  refine ⟨fit,(priced B k _ fit _).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have cast := Nat.cast_le (α := ℝ) |>.mpr load
  push_cast at cast ⊢
  linarith

end UMP.Root.UnitStep.Stack.Tower

namespace UMP.HI.Face.Stair.Layout

open Finset Real Root.UnitStep.Stack Shell.Chain

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n}

/-- The buffered run, not a chosen sequence of successful probes. -/
def bufferedSweep (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  let w := Tower.staged F (Band L m start tip a Z) low high (bandOrder L m start tip a Z) (a+1)
  phase w.device (centralPairs L m start tip a Z) (w.pack (b.load D fun _ => true))

theorem bufferedSweep_spec (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :
    let w := Tower.staged F (Band L m start tip a Z) low high (bandOrder L m start tip a Z) (a+1)
    let z := bufferedSweep start tip a Z D
    w.project z = bandSweep start tip a Z D ∧ w.sync z.table z.pivots.length :=
  Stage.phase_spec _ _ _

/-- A unit covers one constant-size probe, one pending outer-product
term or one unit of padded output area. No RAM timing assumption. -/
theorem buffered_budget (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let b := bandStack F L m start tip a Z
    let R := Band L m start tip a Z
    let D := table B x L m
    let z := bufferedSweep start tip a Z D
    let pay := Tower.budget R (a+1) F low high (bandOrder L m start tip a Z)
      (centralPairs L m start tip a Z) (b.load D fun _ => true)
    Tower.fits R (a+1) z.pivots.length ∧
      (pay : ℝ) ≤ 3625*(2*n)*r*√(1+(z.pivots.length:ℝ)) := by
  intro b R D z pay
  let o := bandOrder L m start tip a Z
  let q := centralPairs L m start tip a Z
  let t := b.load D (fun _ => true)
  let res := bandSweep start tip a Z D
  have eq : z.pivots = res.pivots :=
    congrArg Run.pivots (bufferedSweep_spec start tip a Z D).1
  rw [eq]
  obtain ⟨fit,total⟩ := Tower.budget_le R (a+1) F low high o q t
    (fun j _ => (bandOrder_spec _ _ _ _ _ _ j).2)
  refine ⟨fit,total.trans ?_⟩
  have area : Tower.footprint R (a+1) ≤ 30*(2*n)*r := by
    refine le_trans ?_ (panel_area ind P Q a start).1
    exact sum_le_sum fun j _ => (band_strip (m := m) cap (fun i => (P i).bt) Z j).1
  obtain ⟨visit,mask⟩ := band_masks cap ha ind P Q grade skew Z
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  norm_cast
  calc
    _ ≤ 5*(324*(2*n)*r) + 5*(41*(2*n)*r) + 60*(30*(2*n)*r) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ visit)
        (Nat.mul_le_mul_left _ mask)) (Nat.mul_le_mul_left _ area)
    _ = _ := by ring

end UMP.HI.Face.Stair.Layout
