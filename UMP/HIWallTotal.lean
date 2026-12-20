import UMP.HIWallTrace

/-! # Across all short openings: sum of observed slots, reads and rectangular work -/

namespace UMP.HI.Face.Stair.Logged
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}

def Charge.amount (p : Charge) := p.slots + p.reads + p.products

def Charge.distance (p : Charge) := 2*p.layer+1

private theorem aligned_sum {ps : List Charge} {len : ℕ → ℕ} {limit : ℕ}
    (aLog : Aligned n r B δ ps len limit a f) (measure : Charge → ℕ) (G : ℕ → ℝ)
    (nonneg : ∀ d, 0 ≤ G d)
    (localBound : ∀ p ∈ ps, (measure p : ℝ) ≤ G p.distance) :
    ((ps.map measure).sum : ℝ) ≤ ∑ d ∈ Cost.short r, G d := by
  classical
  have nd : ps.Nodup := List.Nodup.of_map Charge.layer aLog.unique
  have inj : Set.InjOn Charge.distance (ps.toFinset : Set Charge) := by
    intro p mp q mq eq
    have e : p.layer = q.layer := by unfold Charge.distance at eq; omega
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mp)
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mq)
    have ord := List.nodup_iff_injective_get.mp aLog.unique
    have same : (⟨i.val,by simp⟩ : Fin (ps.map Charge.layer).length) = ⟨k.val,by simp⟩ :=
      ord (by simpa [← hi,← hk,List.get_eq_getElem] using e)
    have e' := congrArg Fin.val same
    exact hi.symm.trans ((congrArg ps.get (Fin.ext e')).trans hk)
  have sub : ps.toFinset.image Charge.distance ⊆ Cost.short r := by
    intro d md
    obtain ⟨p,mp,rfl⟩ := mem_image.mp md
    exact (aLog.bills p (List.mem_toFinset.mp mp)).1
  rw [← List.sum_toFinset _ nd,Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ ps.toFinset, G p.distance :=
      sum_le_sum fun p m => localBound p (List.mem_toFinset.mp m)
    _ = ∑ d ∈ ps.toFinset.image Charge.distance, G d := (sum_image inj).symm
    _ ≤ ∑ d ∈ Cost.short r, G d :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nonneg _)

theorem Aligned.total {ps : List Charge} {len : ℕ → ℕ} {limit : ℕ}
    (aLog : Aligned n r B δ ps len limit a f) (hr : 0 < r) (pos : 0 < B)
    (size : limit ≤ r) (deficit : Cost.Deficit r len) :
    ((ps.map Charge.amount).sum : ℝ) ≤
      (3626+540*B*(4*(r:ℝ))^δ)*(2*n)*r*(3*√(r:ℝ)*Cost.logFactor r) := by
  classical
  let C := (3626+540*B*(4*(r:ℝ))^δ)*(2*n)*r
  let G := fun d => C * √(1+(Cost.multiplicity r len d:ℝ))
  have localBound (p : Charge) (mem : p ∈ ps) : (p.amount : ℝ) ≤ G p.distance := by
    obtain ⟨m,b,u,v,_⟩ := aLog.bills p mem
    have le : p.layer ≤ r := by have := (mem_Icc.mp (mem_filter.mp m).1).2; omega
    have sl : p.slots ≤ 2*n*r :=
      b.trans (Nat.mul_le_mul (by omega) le)
    have slot : (p.slots : ℝ) ≤ 2*n*r*√(1+(p.gains:ℝ)) := by
      refine le_trans (b := (2:ℝ)*n*r) (by exact_mod_cast sl) ?_
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by simp))
    calc
      (p.amount : ℝ) ≤ C * √(1+(p.gains:ℝ)) := by
        unfold Charge.amount C
        push_cast
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (add_le_add_right (Nat.cast_le.mpr (aLog.multiplicity size mem)) _))
        (by unfold C; positivity)
  calc
    _ ≤ ∑ d ∈ Cost.short r, G d := aligned_sum aLog _ G (by intro d; unfold G C; positivity) localBound
    _ ≤ _ := by
      unfold G
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Cost.root_sum_bound hr deficit) (by unfold C; positivity)

theorem Aligned.repair_bound {ps : List Charge} {len : ℕ → ℕ} {limit : ℕ}
    (aLog : Aligned n r B δ ps len limit a f) (hr : 0 < r) (pos : 0 < B)
    (size : limit ≤ r) (deficit : Cost.Deficit r len) :
    ((ps.map Charge.repair).sum : ℝ) ≤
      allowance n r B δ * (5*√(r:ℝ)*Cost.logFactor r) := by
  let K := allowance n r B δ
  have hk : 0 ≤ K := by unfold K allowance; positivity
  let G := fun d : ℕ => K * (1+2*(d:ℝ)*Cost.multiplicity r len d/√(r:ℝ))
  have localBound (p : Charge) (mem : p ∈ ps) : (p.repair : ℝ) ≤ G p.distance := by
    have bound := (aLog.bills p mem).2.2.2.2
    apply le_trans bound
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (aLog.multiplicity size mem))
        (by positivity)) (by positivity))) hk
  apply le_trans (aligned_sum aLog Charge.repair G (by intro d; unfold G; positivity) localBound)
  unfold G
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div]
  apply mul_le_mul_of_nonneg_left _ hk
  have c := Cost.phase_count_bound hr deficit
  have v : (∑ d ∈ Cost.short r, 2*(d:ℝ)*Cost.multiplicity r len d)/√(r:ℝ) ≤
      2*√(r:ℝ)*Cost.logFactor r := by
    simp_rw [mul_assoc (2:ℝ) (↑_ : ℝ)]
    rw [← mul_sum,div_le_iff₀ (by positivity),mul_right_comm,mul_assoc (2:ℝ),← mul_assoc (√(r:ℝ)),
      Real.mul_self_sqrt (Nat.cast_nonneg r)]
    linarith [Cost.length_sum_fibers (Cost.short r) deficit]
  linarith

end UMP.HI.Face.Stair.Logged
