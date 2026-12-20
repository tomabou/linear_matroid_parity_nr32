import UMP.RootSweepPrice

/-!
# A fixed-seed physical band sweep

The input order is the one used by the three-cursor search. The
charge below sums the actual rectangular .work records separately
from timestamped comparison, liveness and factor probes.
-/

namespace UMP.HI.Face.Stair.Layout
open Finset Real Root.UnitStep.Stack Shell.Chain UMP.Cost.ChainPanel

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a q h : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)

def tiledSweep (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  phase (Tower.tiled seed hq R low high o (a+1))
    (centralPairs L m start tip a Z) (w.pack (b.load D fun _ => true))

theorem tiledSweep_eq (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :
    tiledSweep seed hq start tip a Z D = bufferedSweep start tip a Z D := by
  unfold tiledSweep
  dsimp only
  rw [Tower.tiled_eq _ _ _ _ _ _ _ (fun j _ => (bandOrder_spec _ _ _ _ _ _ j).2)]
  rfl

theorem tiledSweep_spec (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :
    let w := Tower.staged F (Band L m start tip a Z) low high (bandOrder L m start tip a Z) (a+1)
    let z := tiledSweep seed hq start tip a Z D
    w.project z = bandSweep start tip a Z D ∧ w.sync z.table z.pivots.length := by
  rw [tiledSweep_eq]
  exact bufferedSweep_spec _ _ _ _ _

def readCharge (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let p := Tower.loadLog F R low high (bandOrder L m start tip a Z) (a+1)
    (centralPairs L m start tip a Z) (b.load D fun _ => true)
  reads p (tiledSweep seed hq start tip a Z D).pivots.length

def tensorCharge (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let z := tiledSweep seed hq start tip a Z D
  Tower.rectWork seed hq R low high (bandOrder L m start tip a Z) (a+1)
    (b.load D fun _ => true) z.pivots

variable {δ C : ℝ}

theorem tiledSweep_charge (rate : Rate seed hq C δ) (pos : 0 < C)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let R := Band L m start tip a Z
    let D := table B x L m
    let z := tiledSweep seed hq start tip a Z D
    Tower.fits R (a+1) z.pivots.length ∧
      (readCharge seed hq start tip a Z D : ℝ) ≤
        3625*(2*n)*r*√(1+(z.pivots.length:ℝ)) ∧
      (tensorCharge seed hq start tip a Z D : ℝ) ≤
        540*C*(4*(r:ℝ))^δ*(2*n)*r*√(1+(z.pivots.length:ℝ)) := by
  intro R D z
  let o := bandOrder L m start tip a Z
  let b := bandStack F L m start tip a Z
  let u := b.load D fun _ => true
  have eq : z = bufferedSweep start tip a Z D := tiledSweep_eq _ _ _ _ _ _ _
  obtain ⟨fit,pay⟩ := buffered_budget cap ha ind P Q grade skew Z
  have fit' : Tower.fits R (a+1) z.pivots.length := eq.symm ▸ fit
  refine ⟨fit',?_,?_⟩
  · have zp : z.pivots = (bandSweep start tip a Z D).pivots :=
      congrArg Run.pivots (tiledSweep_spec seed hq start tip a Z D).1
    unfold readCharge
    dsimp only
    rw [show tiledSweep seed hq start tip a Z D = z from rfl,zp]
    rw [show (bufferedSweep start tip a Z (table B x L m)).pivots = (bandSweep start tip a Z D).pivots from
      congrArg Run.pivots (bufferedSweep_spec start tip a Z D).1] at pay
    exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans pay
  · have area : Tower.footprint R (a+1) ≤ 30*(2*n)*r := by
      refine le_trans ?_ (panel_area ind P Q a start).1
      exact sum_le_sum fun j _ => (band_strip (m := m) cap (fun i => (P i).bt) Z j).1
    have size : Fintype.card (R 0) ≤ r := by simpa [R,Band] using card_le_univ Z
    have bound : 2*z.pivots.length ≤ r :=
      ((fit' 0).trans (min_le_left _ _)).trans size
    have priced := Tower.rectWork_le seed hq R low high o (a+1) u z.pivots rate pos
      (fun j => bandOrder_spec _ _ _ _ _ _ j) bound fit'
    refine priced.trans ?_
    have ar : (Tower.footprint R (a+1):ℝ) ≤ 30*(2*n)*r := by exact_mod_cast area
    exact (mul_le_mul_of_nonneg_left ar (by positivity)).trans_eq (by ring)

end UMP.HI.Face.Stair.Layout
