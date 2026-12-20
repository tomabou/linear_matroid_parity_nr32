import UMP.WallEventSum
import UMP.WallRecoverMain

/-! # Concrete deterministic solver, optimality and the five measured totals

There is no hypothesis about wall outputs or graph correctness. The
left side counts only the fields in Compact.recorded. In particular
this theorem cannot be used as a bound on RAM ticks.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
set_option synthInstance.maxSize 4096

theorem recorded_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v)
      (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
        let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
        let z := counted seed hu p R hq (sharedSweepGraph F n r) A
        Optimal A z.1.1.run.suffixRun.last ∧
        (∃ l, Route A ∅ l z.1.1.run.suffixRun.last ∧
          Account z.1.1.run (longLayer r - 2) (lengths ∅ l)) ∧
        z.2 ≤ 225*(n*r)*r.sqrt ∧
        (recorded z:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  have half := half_pos he
  obtain ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,run⟩ := counted_uniform F half
  obtain ⟨K,hK,total⟩ := recorded_absorb (F := F) hb hc half.le (half_lt_self he)
  refine ⟨q,k,hq,R,u,v,hu,seed,K,hK,?_⟩
  intro r n A ha
  rw [sharedSweepGraph_eq]
  obtain ⟨opt,measured,work,_,_,packets⟩ := run r n A ha
  obtain ⟨l,path,account,_⟩ := measured.one_route
  exact ⟨opt,⟨l,path,account⟩,packets,total _ ha.1 measured work packets⟩

end UMP.HI.Face.Stair.Logged.Compact
