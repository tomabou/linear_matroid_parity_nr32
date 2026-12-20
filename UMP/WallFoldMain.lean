import UMP.WallFoldPhase

/-! # Uniform deterministic solver with the forward and backward work included

The sixth term includes building sparse supports, representative-based
transfer, oriented witnesses and the forward sweep. This is an event
bound. Dictionary calls are counted as calls, not as RAM instructions.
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

def fused (A : PairMatrix F r n) : ((Combined F r n × List Charge) × ℕ) × ℕ :=
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  let z := fusedLoop seed hu (longLayer r - 2) 2 three.table
  (((⟨first,three,z.1.1.1⟩,z.1.1.2),z.1.2),z.2)

def accounted (z : ((Combined F r n × List Charge) × ℕ) × ℕ) :=
  recorded z.1 + z.2

private theorem layers_le {c w : ℕ}
    (h : w ≤ (longLayer r-2)*(2*c*(n*r))) :
    w ≤ c*(n*r)*r.sqrt := by
  have sq : 2*(longLayer r-2) ≤ r.sqrt := by
    have := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
    unfold longLayer
    omega
  exact h.trans (by
    rw [show (longLayer r-2)*(2*c*(n*r)) = c*(n*r)*(2*(longLayer r-2)) by ring]
    exact Nat.mul_le_mul_left _ sq)

theorem fused_spec [Fintype F] (ha : Admissible A) (hb : 0 < b) :
    let z := fused seed hu p R hq A
    z.1.1 = priced seed hu p R hq (install (foldGraph F n r)) A ∧
    z.1.2 ≤ 225*(n*r)*r.sqrt ∧ z.2 ≤ 100000*(n*r)*r.sqrt := by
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
  obtain ⟨eq,vol,bill⟩ := fusedLoop_spec (f := longLayer r - 2) seed hu ha hh good rd
    le_rfl (by unfold longLayer;omega)
  refine ⟨?_,layers_le vol,layers_le bill⟩
  refine Eq.trans ?_ (counted_eq seed hu p R hq (foldGraph F n r))
  dsimp only [fused,counted]
  dsimp only [three,first] at eq
  rw [eq]

private theorem transfer_bound {ε : ℝ} (he : 0 < ε) (hr : 0 < r)
    {w : ℕ} (le : w ≤ 100000*(n*r)*r.sqrt) :
    (w:ℝ) ≤ 100000 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  calc
    _ ≤ (↑(100000*(n*r)*r.sqrt : ℕ):ℝ) := by exact_mod_cast le
    _ ≤ 100000 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2) := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num,
        Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
      push_cast
      rw [← mul_assoc (100000 * (2*(n:ℝ))) (r:ℝ) (√(r:ℝ))]
      refine mul_le_mul ?_ Real.nat_sqrt_le_real_sqrt (by positivity) (by positivity)
      nlinarith [show 0 ≤ (n:ℝ)*r by positivity]
    _ ≤ _ := by
      have one : 1 ≤ (r:ℝ) := by exact_mod_cast hr
      gcongr
      exact le_add_of_nonneg_right he.le

/-- No graph rule, transfer assumption or bound on duplicate multiplicities
is provided by the caller. Both tensor seeds precede the input dimensions. -/
theorem fused_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v)
      (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
        let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
        let z := fused seed hu p R hq A
        Optimal A z.1.1.1.run.suffixRun.last ∧
        (∃ l, Route A ∅ l z.1.1.1.run.suffixRun.last ∧
          Account z.1.1.1.run (longLayer r - 2) (lengths ∅ l)) ∧
        z.1.2 ≤ 225*(n*r)*r.sqrt ∧ z.2 ≤ 100000*(n*r)*r.sqrt ∧
        (accounted z:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  have half := half_pos he
  obtain ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,run⟩ := priced_uniform F half
  obtain ⟨K,hK,total⟩ := recorded_absorb (F := F) hb hc half.le (half_lt_self he)
  refine ⟨q,k,hq,R,u,v,hu,seed,K+100000,by positivity,?_⟩
  intro r n A ha p z
  obtain ⟨eq,vol,extra⟩ := fused_spec seed hu p R hq ha (Nat.succ_pos _)
  obtain ⟨measured,work,_,_⟩ := run r n A ha _ (foldGraph_required A)
  change z.1.1 = _ at eq
  rw [← eq] at measured work
  obtain ⟨l,path,account,_⟩ := measured.one_route
  refine ⟨measured.optimal,⟨l,path,account⟩,vol,extra,?_⟩
  rw [accounted,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (total z.1 ha.1 measured work vol) (transfer_bound he ha.1 extra)

end UMP.HI.Face.Stair.Logged.Compact
