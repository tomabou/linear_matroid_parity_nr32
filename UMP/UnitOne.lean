import UMP.UnitOneBound
import UMP.RootSweepPrice

/-! # Length one with scalar costs

The first inequality below includes the reference tally as an extra
nonnegative term to support composition with prior route bounds. Runtime
uses only `run`. The second theorem picks a single coefficient tensor
before either dimension and needs no product budget as an assumption.
-/

namespace UMP.UnitOne
open Virtual
variable {F : Type} [Field F] [DecidableEq F] {q k : ℕ}
variable {R : Rect.Seed F q k} {hq : 2 ≤ q} {C δ : ℝ}

theorem uniform (rate : Root.UnitStep.Stack.Rate R hq C δ) (pos : 0 < C) (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, ∀ (A : PairMatrix F r n) (ha : Admissible A),
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let t := UnitBatch.Dense.finish p R hq A
      let z := run R hq A
      z.1 = UnitFirst.encode t.chosen t.active t.table ∧ UnitBatch.Result A t ∧
        ((z.2 + t.work : ℕ):ℝ) ≤ K * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ := by
  refine ⟨11000+72*C*(4:ℝ)^δ,by positivity,?_⟩
  intro r n A ha p t z
  have hr := ha.1
  have hn : r ≤ n*2 := by
    have h := Matrix.rank_le_card_width A
    simpa [ha.2] using h
  have hb : 0 < rootUp r := Nat.succ_pos _
  obtain ⟨hs,lo,hu,ht⟩ := UnitBatch.ceil_bounds hr hn
  let U := C * (↑(4*r):ℝ)^δ * Cost.shape r (↑(n*2):ℝ) ((rootUp r:ℝ)^2)
  have hU : 0 ≤ U := by unfold U Cost.shape; positivity
  have budget : Buffer.Budget p R hq U := by
    intro l _
    exact rate r (rootUp r) (n*2) (4*r) hr hb hs
      (Rect.pad r (rootUp r) (Buffer.left l)) (Rect.pad (rootUp r) (n*2) (Buffer.right l))
  have eq : t = UnitBatch.finish p R hq A := UnitBatch.Dense.finish_eq p R hq A
  have ref := UnitBatch.finish_full p R hq A hb budget hU
  dsimp only at ref
  rw [← eq] at ref
  obtain ⟨good,_,probes,fl,work⟩ := ref
  obtain ⟨e,h⟩ := run_spec A (by omega) (flush_bound budget)
  obtain ⟨complete,_⟩ := good.2.2
  have hf := (UnitBatch.flush_bound hb fl complete.independent.bound).trans hu
  have hL := work.trans (mul_le_mul_of_nonneg_right hu hU)
  have hmax : U ≤ C*(4:ℝ)^δ * (r:ℝ)^δ * (9*r*(↑(n*2):ℝ)) := by
    unfold U
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
      (Nat.cast_nonneg r),← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  exact ⟨e,good,total_bound hr hδ rfl h probes lo hf (limit_le hU hr hn ht) hL hmax⟩

theorem fixed (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ (A : PairMatrix F r n) (ha : Admissible A),
        let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
        let t := UnitBatch.Dense.finish p R hq A
        let z := run R hq A
        z.1 = UnitFirst.encode t.chosen t.active t.table ∧ UnitBatch.Result A t ∧
          (z.2:ℝ) ≤ K * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ := by
  obtain ⟨q,k,hq,R,C,pos,rate⟩ := Root.UnitStep.Stack.rate_exists F hδ
  obtain ⟨K,hK,hm⟩ := uniform rate pos hδ.le
  refine ⟨q,k,hq,R,K,hK,?_⟩
  intro r n A ha p t z
  obtain ⟨e,h,c⟩ := hm r n A ha
  exact ⟨e,h,(Nat.cast_le.mpr (Nat.le_add_right z.2 t.work)).trans c⟩

end UMP.UnitOne
