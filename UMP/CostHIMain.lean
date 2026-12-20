import UMP.CostHIPhase
import UMP.CostOpening

/-! # Uniform solver including sparse search, freezing and tiled suffix work

This bounds the recorded operations of the given run. It does not price
operations left implicit by the existing graph and dictionary interfaces.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r u v : ℕ} {A : PairMatrix F r n}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

variable {b q k : ℕ} (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def onlineSolve (A : PairMatrix F r n) : (((Combined F r n × List Charge) × ℕ) × ℕ) × ℕ :=
  let first := UnitBatch.Dense.finish p R hq A
  let updated := Carry.opening seed hu first.table
  let three := updated.1
  let z := onlineLoop seed hu (longLayer r - 2) 2 three.table
  ((((⟨first,three,z.1.1.1.1⟩,z.1.1.1.2),z.1.1.2),z.1.2),updated.2+z.2)

private theorem online_layers_le {c w : ℕ}
    (h : w ≤ (longLayer r-2)*(2*c*(n*r))) :
    w ≤ c*(n*r)*r.sqrt := by
  have sq : 2*(longLayer r-2) ≤ r.sqrt := by
    have := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
    unfold longLayer
    omega
  exact h.trans (by
    rw [show (longLayer r-2)*(2*c*(n*r)) = c*(n*r)*(2*(longLayer r-2)) by ring]
    exact Nat.mul_le_mul_left _ sq)

theorem online_spec [Fintype F] {B δ : ℝ} (rate : Rate seed hu B δ) (pos : 0 < B) (ha : Admissible A) (hb : 0 < b) :
    let z := onlineSolve seed hu p R hq A
    z.1.1.1 = priced seed hu p R hq (install (foldGraph F n r)) A ∧
    z.1.1.2 ≤ 225*(n*r)*r.sqrt ∧ z.1.2 ≤ 179660*(n*r)*r.sqrt ∧
        (z.2:ℝ) ≤ 100212 * Carry.longCost n r B δ + Carry.longCost n r B δ := by
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  have agree : three = Three.Batch.openBoth p R hq A := by
    unfold three first
    rw [UnitBatch.Dense.finish_eq]
    simp only [Three.Batch.Dense.finish_eq]
    rfl
  have h := Three.Batch.openBoth_spec p R hq A hb
  dsimp only at h
  rw [← agree] at h
  obtain ⟨_,rd,⟨hh,good⟩,_⟩ := h
  obtain ⟨eq,vol,bill,ticks⟩ := onlineLoop_spec (f := longLayer r - 2) seed hu rate pos ha hh good rd
    le_rfl (by unfold longLayer;omega)
  have tail : (longLayer r - 2) * (354000*(n*r)) + 2660*(n*r)*r.sqrt ≤
      179660*(n*r)*r.sqrt := by
    rw [show 179660 = 177000 + 2660 by decide,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (online_layers_le (c := 177000) le_rfl) le_rfl
  have one : UnitBatch.Result A first := by
    unfold first
    rw [UnitBatch.Dense.finish_eq]
    exact UnitBatch.finish_spec p R hq A hb
  obtain ⟨hfirst,_⟩ := one.2.2
  have fee := Carry.opening_le seed hu first.table rate pos ha hfirst hh
  dsimp only [onlineSolve]
  rw [Carry.opening_eq]
  refine ⟨?_,online_layers_le vol,bill.trans tail,?_⟩
  swap
  · rw [Nat.cast_add]
    exact add_le_add fee ticks
  refine Eq.trans ?_ (counted_eq seed hu p R hq (foldGraph F n r))
  dsimp only [counted]
  dsimp only [three,first] at eq
  rw [eq]

private theorem online_transfer_bound {ε : ℝ} (he : 0 < ε) (hr : 0 < r)
    {w : ℕ} (le : w ≤ 179660*(n*r)*r.sqrt) :
    (w:ℝ) ≤ 179660 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  calc
    _ ≤ (↑(179660*(n*r)*r.sqrt : ℕ):ℝ) := by exact_mod_cast le
    _ ≤ 179660 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2) := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num,
        Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
      push_cast
      rw [← mul_assoc (179660 * (2*(n:ℝ))) (r:ℝ) (√(r:ℝ))]
      refine mul_le_mul ?_ Real.nat_sqrt_le_real_sqrt (by positivity) (by positivity)
      nlinarith [show 0 ≤ (n:ℝ)*r by positivity]
    _ ≤ _ := by
      have one : 1 ≤ (r:ℝ) := by exact_mod_cast hr
      gcongr
      exact le_add_of_nonneg_right he.le


def onlineCost (z : (((Combined F r n × List Charge) × ℕ) × ℕ) × ℕ) :=
  accounted z.1 + z.2

theorem online_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v)
      (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
        let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
        let z := onlineSolve seed hu p R hq A
        Optimal A z.1.1.1.1.run.suffixRun.last ∧
        (∃ l, Route A ∅ l z.1.1.1.1.run.suffixRun.last ∧
          Account z.1.1.1.1.run (longLayer r - 2) (lengths ∅ l)) ∧
        (onlineCost z:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by

  have half := half_pos he
  obtain ⟨q,k,hq,R,C,hc,initial⟩ := UnitBatch.Dense.uniform F half
  obtain ⟨u,v,hu,seed,B,hb,rate⟩ := rate_exists F half
  obtain ⟨K,hK,total⟩ := recorded_absorb (F := F) hb hc half.le (half_lt_self he)
  obtain ⟨L,hL,suffix⟩ := Carry.longCost_absorb hb half.le (half_lt_self he)
  refine ⟨q,k,hq,R,u,v,hu,seed,(K+179660)+(100212*L+L),by positivity,?_⟩
  intro r n A ha p z
  obtain ⟨eq,vol,extra,tail⟩ := online_spec seed hu p R hq rate hb ha (Nat.succ_pos _)
  obtain ⟨measured,_,_⟩ := priced_spec seed hu p R hq rate hb ha (foldGraph_required A) (Nat.succ_pos _)
  obtain ⟨_,_,_,cost⟩ := initial r n A ha
  have work : ((priced seed hu p R hq (install (foldGraph F n r)) A).1.one.work:ℝ) ≤
      C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^(ε/2) := cost
  change z.1.1.1 = _ at eq
  rw [← eq] at measured work
  obtain ⟨l,path,account,_⟩ := measured.one_route
  refine ⟨measured.optimal,⟨l,path,account⟩,?_⟩
  rw [onlineCost,Nat.cast_add,add_mul,add_mul]
  refine add_le_add ?_ (tail.trans ?_)
  swap
  · rw [add_mul,add_mul]
    refine add_le_add ?_ (suffix ha.1)
    rw [mul_assoc 100212 L, mul_assoc 100212 (L * _)]
    exact mul_le_mul_of_nonneg_left (suffix ha.1) (by norm_num)
  rw [accounted,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (total z.1.1 ha.1 measured work vol) (online_transfer_bound he ha.1 extra)

end UMP.HI.Face.Stair.Logged.Compact
