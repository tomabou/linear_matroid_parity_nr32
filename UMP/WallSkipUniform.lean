import UMP.WallSkipRun

/-! # Uniform seeds and aggregate materialized row counts

The exact arithmetic progression of phase indices bounds the number of
wall-length slots across the entire main run, including unsuccessful
openings. Costs internal to each slot are separate.
-/

namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual

private theorem sum_slots {n r a f : ℕ} {ps : List Charge}
    (layers : ps.map Charge.layer = List.range' a f)
    (billed : ∀ p ∈ ps, p.slots ≤ slotBound n r p.layer) :
    2*(ps.map Charge.slots).sum + f*r ≤
      r*f*(a+a+f) + f*4*(2*n + r + 2*(2*n+r+1)) := by
  induction f generalizing ps a with
  | zero =>
    have nil : ps = [] := by simpa using layers
    simp [nil]
  | succ f ih =>
    cases ps with
    | nil => simp [List.range'_succ] at layers
    | cons p ps =>
      rw [List.map_cons,List.range'_succ] at layers
      obtain ⟨e,w⟩ := List.cons.inj layers
      have prev := ih w (fun q m => billed q (List.mem_cons_of_mem _ m))
      have first := (billed p List.mem_cons_self).trans (min_le_right _ _)
      rw [e] at first
      simp only [List.map_cons,List.sum_cons]
      nlinarith

theorem slot_total {n r : ℕ} {ps : List Charge}
    (layers : ps.map Charge.layer = List.range' 2 (longLayer r-2))
    (billed : ∀ p ∈ ps, p.slots ≤ slotBound n r p.layer) :
    (ps.map Charge.slots).sum ≤ r^2/8 + (6*n+3*r+2) * r.sqrt := by
  let y := longLayer r - 2
  have sq : 4*y*(y+3) ≤ r ∧ 2*y ≤ r.sqrt := by
    by_cases z : y = 0
    · simp [z]
    have le : 2*y+3 ≤ r.sqrt := by
      have bound := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
      unfold y longLayer at *
      omega
    have bound := Nat.le_sqrt.mp le
    exact ⟨by nlinarith,by omega⟩
  have bill : 2*(ps.map Charge.slots).sum + y*r ≤
      r*y*(2+2+y) + y*4*(2*n + r + 2*(2*n+r+1)) := sum_slots layers billed
  have first := Nat.mul_le_mul_left r sq.1
  have second := Nat.mul_le_mul_left (6*n+3*r+2) sq.2
  have whole : 8*(ps.map Charge.slots).sum ≤ r^2 + 8*((6*n+3*r+2)*r.sqrt) := by
    nlinarith
  omega


theorem priced_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v) (B : ℝ),
    0 < C ∧ 0 < B ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A, ∀ rule : Rule F n r,
      Required A rule →
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := priced seed hu p R hq rule A
      Measured A B δ z ∧
      (z.1.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ ∧
      z.1.one.flushes = 2*z.1.one.chosen.card / rootUp r + 1 ∧
      (z.2.map Charge.slots).sum ≤ r^2/8 + (6*n+3*r+2)*r.sqrt := by
  obtain ⟨q,k,hq,R,C,hc,cost⟩ := UnitBatch.Dense.uniform F hδ
  obtain ⟨u,v,hu,seed,B,hb,rate⟩ := rate_exists F hδ
  refine ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,?_⟩
  intro r n A ha rule w p z
  obtain ⟨_,_,f,work⟩ := cost r n A ha
  obtain ⟨ok,per,_⟩ := priced_spec seed hu p R hq rate hb ha w (Nat.succ_pos _)
  obtain ⟨_,_,_,_,aligned⟩ := ok.one_route
  exact ⟨ok,work,f,slot_total aligned.layers per⟩

end UMP.HI.Face.Stair.Logged.Compact
