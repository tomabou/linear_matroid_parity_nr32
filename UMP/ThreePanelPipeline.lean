import UMP.ThreePanel
import UMP.ThreePanelDense
import UMP.UnitBatchExec
import UMP.HIDirectPipeline

/-! # From the dense opening to the actual carried search

The report stores both components of the opening and the result of
the remaining phases. The gain history is only a proof witness.
-/
namespace UMP.HI.Face.Stair.Direct
open Dictionary Augment Layers Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r b q k : ℕ}
    (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

structure Measured (F : Type) (r n : ℕ) where
  one : UnitBatch.Output F r n
  three : Three.Batch.Output F r n
  run : Output F r n

def buffered (A : PairMatrix F r n) : Measured F r n :=
  let u := UnitBatch.Dense.finish p R hq A
  let z := Three.Batch.Dense.finish (Stored.unpack u.table)
  ⟨u,z,stages (longLayer r - 2) 2 z.table⟩

theorem buffered_spec [Fintype F] (A : PairMatrix F r n) (hb : 0 < b) :
    let z := buffered p R hq A
    let out := z.run.suffixRun
    Optimal A out.last ∧ out.toSnapshot.valid A ∧
      (∃ l, Route A ∅ l out.last ∧ Account z.run (lengths ∅ l) 2) ∧
      Ready A 2 z.three.chosen ∧
      z.three.chosen.card = z.one.chosen.card + z.three.hits ∧
      distance z.one.chosen z.three.chosen = 3*z.three.hits ∧
      z.three.visits ≤ 2*r + 4*n + 20*n*r := by
  let z := buffered p R hq A
  have agree : z.three = Three.Batch.openBoth p R hq A := by
    unfold z buffered
    rw [UnitBatch.Dense.finish_eq]
    simp only [Three.Batch.Dense.finish_eq]
    rfl
  have base : z.one.chosen = (UnitPhase.first A).2 := by
    unfold z buffered
    rw [UnitBatch.Dense.finish_eq]
    exact (UnitBatch.finish_spec p R hq A hb).1.eq_first
  have h := Three.Batch.openBoth_spec p R hq A hb
  dsimp only at h
  rw [← agree,← base] at h
  obtain ⟨⟨pre,seg,last⟩,rd,⟨hh,good⟩,cnt,dist,cost⟩ := h
  obtain ⟨val,l,run,paid⟩ := stages_spec (b := hh) (f := longLayer r-2)
    rd good (by unfold longLayer; omega)
  exact ⟨run.optimal,val,⟨pre ++ l,seg.join run,paid.prefixing
    (fun _ => Route.lengths_prefix last)⟩,rd,cnt,dist,cost⟩

/-- One seed precedes the dimensions. This does not charge execution
of the entire search. In particular a panel visit is still a visit,
and the long and short calls are counted separately. -/
theorem buffered_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := buffered p R hq A
      let out := z.run.suffixRun
      Optimal A out.last ∧ out.toSnapshot.valid A ∧
      (∃ l, Route A ∅ l out.last ∧ Account z.run (lengths ∅ l) 2) ∧
      (z.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ ∧
      z.one.flushes = 2*z.one.chosen.card / rootUp r + 1 ∧
      z.three.chosen.card = z.one.chosen.card + z.three.hits ∧
      distance z.one.chosen z.three.chosen = 3*z.three.hits ∧
      z.three.visits ≤ 2*r + 4*n + 20*n*r := by
  obtain ⟨q,k,hq,R,C,hc,cost⟩ := UnitBatch.Dense.uniform F hδ
  refine ⟨q,k,hq,R,C,hc,?_⟩
  intro r n A ha p z out
  obtain ⟨_,_,f,w⟩ := cost r n A ha
  obtain ⟨opt,val,route,_,rest⟩ := buffered_spec p R hq A (Nat.succ_pos _)
  exact ⟨opt,val,route,w,f,rest⟩

end UMP.HI.Face.Stair.Direct
