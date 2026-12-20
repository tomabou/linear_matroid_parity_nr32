import UMP.UnitRestoreLong

/-! # One tensor for all long suffixes

The restoration path and the sparse-search report are the same as in
the original drive. The cost on the left below is the actual scalar
decoder/restoration component, not a cost for the remaining searches.
-/

namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Meter.Augmented Finset Real Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)}

theorem scalarDrive_tiled (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (f : ℕ) (T : Stored.Packed F s Z) :
    let z := scalarDrive R hq f s Z T
    let u := tiledDrive R hq f s Z T
    (z.1,z.2.1) = (u.1,u.2.1) :=
  (scalarDrive_online R hq f T).trans (tiledDrive_online R hq f T).symm

theorem scalarDrive_uniform (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (K : ℝ), 0 < K ∧
    ∀ {n r : ℕ} {A : PairMatrix F r n} {s : UMP.Selection n} {Z : Finset (Fin r)}
      {T : Stored.Packed F s Z}, Admissible A → ∀ h : Completed A s Z,
        Stored.unpack T = fundamental h → Ready A (longLayer r) s →
        let z := scalarDrive R hq (r/2+1) s Z T
        z.1 = drive (r/2+1) s Z T ∧ z.2.1 ≤ 76*(n*r)*r.sqrt ∧
          (z.2.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨q,k,hq,R,C,hC,rate⟩ := rate_exists F (half_pos he)
  obtain ⟨K,hK,total⟩ := longCost_absorb hC (half_pos he).le (half_lt_self he)
  refine ⟨q,k,hq,R,13*K,by positivity,?_⟩
  intro n r A s Z T ad h good rd z
  obtain ⟨eq,le,c⟩ := scalarDrive_spec R hq rate hC ad h good rd
  exact ⟨eq,le,c.trans ((mul_le_mul_of_nonneg_left (total (n := n) ad.1)
    (by norm_num : (0:ℝ) ≤ 13)).trans_eq (by ring))⟩

end UMP.HI.Carry
