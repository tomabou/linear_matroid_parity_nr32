import UMP.WallSurvey

/-! # A uniform concrete solver with packet accounts on the same route

The short phases use one scattered index and shared predecessor tapes.
The last component of the output measures packet volume and the named
planner events. It does not include building all continuations, the
implementation of lookups, or the complete RAM instruction trace.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)
variable {b q k : ℕ} (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def counted (graph : Graphs F n r) (A : PairMatrix F r n) :
    (Combined F r n × List Charge) × ℕ :=
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  let z := surveyed seed hu graph (longLayer r - 2) 2 three.table
  ((⟨first,three,z.1.1⟩,z.1.2),z.2)

theorem counted_eq (graph : Graphs F n r) :
    (counted seed hu p R hq graph A).1 = priced seed hu p R hq (install graph) A := by
  simp only [counted,priced,surveyed_eq]

theorem counted_le [Fintype F] (ha : Admissible A) (hb : 0 < b) :
    (counted seed hu p R hq (sweepGraph F n r) A).2 ≤ 225*(n*r)*r.sqrt := by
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
  have le := surveyed_le (f := longLayer r - 2) seed hu ha hh good rd le_rfl
    (by unfold longLayer; omega)
  have sq : 2*(longLayer r-2) ≤ r.sqrt := by
    have := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
    unfold longLayer
    omega
  exact le.trans (by
    calc
      _ = 225*(n*r)*(2*(longLayer r-2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sq)

theorem counted_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v) (B : ℝ),
    0 < C ∧ 0 < B ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := counted seed hu p R hq (sweepGraph F n r) A
      Optimal A z.1.1.run.suffixRun.last ∧ Measured A B δ z.1 ∧
      (z.1.1.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ ∧
      z.1.1.one.flushes = 2*z.1.1.one.chosen.card / rootUp r + 1 ∧
      (z.1.2.map Charge.slots).sum ≤ r^2/8 + (6*n+3*r+2)*r.sqrt ∧
      z.2 ≤ 225*(n*r)*r.sqrt := by
  obtain ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,run⟩ := priced_uniform F hδ
  refine ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,?_⟩
  intro r n A ha p z
  obtain ⟨ok,work,flush,slots⟩ := run r n A ha _ (sweepGraph_required A)
  have eq : z.1 = priced seed hu p R hq (install (sweepGraph F n r)) A := by
    unfold z
    rw [counted_eq]
  have volume : z.2 ≤ 225*(n*r)*r.sqrt := by
    unfold z
    exact counted_le seed hu p R hq ha (Nat.succ_pos _)
  rw [eq]
  exact ⟨ok.optimal,ok,work,flush,slots,volume⟩

end UMP.HI.Face.Stair.Logged.Compact
