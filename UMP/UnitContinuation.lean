import UMP.UnitDistinct
import UMP.UnitBoundary
import UMP.UnitFront
import UMP.UnitStepBudget

/-! # The actual continuation on the encoded prefix dictionary -/
namespace UMP.UnitCost.Complete
open Augment Dictionary Dictionary.Three Root.UnitStep.Stack UnitAlphabet
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r q d m : ℕ} {A : PairMatrix F r n}
    {R : Rect.Seed F q d} {hq : 2 ≤ q} {ε C K : ℝ}
open HI

def more (R : Rect.Seed F q d) (hq : 2 ≤ q) : Code F (Front.State F) (Array Bool) :=
  .pipe (.both (.pipe .fst Boundary.rounds) (.pipe .snd .fst)) (Phased.chain R hq)

theorem more_eq (A : PairMatrix F r n) (x : Front.State F) :
    let b := Boundary.rounds.run A ()
    let z := Phased.exe R hq r n (b.1,x.2.1)
    (more R hq).run A x = (z.1, 1+b.2+1+(1+1+1)+1+z.2+1) := by
  simp only [more,Code.run,Phased.chain_run]

theorem more_spec {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    (x : Front.State F) (enc : x.2.1 = UnitFirst.encode s Z T)
    (rate : Rate R hq C (ε/2)) (pos : 0 < C) (he : 0 < ε)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : UnitSearch.FitsSize n r m) (rd : Layers.Ready A 2 s) :
    let z := (more R hq).run A x
    z.1.size = n ∧ Optimal A (selected n z.1) ∧
      (z.2:ℝ) ≤ 2*UnitLater.total C (ε/2) m n r + ↑(200*(n+r+1)) := by
  obtain ⟨count,le⟩ := Boundary.rounds_spec A ad.1
  obtain ⟨size,opt,amt⟩ := Phased.optimal R hq rate pos (half_pos he).le ad h good cap rd
  rw [more_eq,count,enc]
  refine ⟨size,opt,?_⟩
  push_cast
  have b := Nat.cast_le (α := ℝ) |>.mpr le
  push_cast at b
  linarith only [b,amt,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) n]

theorem more_uniform (rate : Rate R hq C (ε/2)) (pos : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) {n r : ℕ} {A : PairMatrix F r n}
      {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
      (x : Front.State F), x.2.1 = UnitFirst.encode s Z T →
      Admissible A → ∀ h : Completed A s Z, Stored.unpack T = fundamental h →
      UnitSearch.FitsSize n r m → Layers.Ready A 2 s →
      let z := (more R hq).run A x
      z.1.size = n ∧ Optimal A (selected n z.1) ∧
        (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * UnitLater.rankFactor m r ε := by
  obtain ⟨L,hL,bound⟩ := UnitLater.absorb pos (half_pos he).le (half_lt_self he)
  refine ⟨2*L+600,by positivity,?_⟩
  intro m n r A s Z T x enc ad h good cap rd z
  obtain ⟨sz,opt,cost⟩ := more_spec x enc rate pos he ad h good cap rd
  have dim := UnitSearch.dim ad
  have hr := ad.1
  have hn : 0 < n := by omega
  have lim : 200*(n+r+1) ≤ 600*(2*n)*r := by
    have := Nat.le_mul_of_pos_right (2*n) hr
    rw [Nat.mul_assoc 600]
    omega
  have extra := linear_pay he hr lim
  rw [Nat.cast_ofNat] at extra
  refine ⟨sz,opt,cost.trans ?_⟩
  have base := mul_le_mul_of_nonneg_left (UnitLater.rankFactor_base m r ε)
    (show 0 ≤ 600 * (↑(2*n) : ℝ) by positivity)
  have total := bound m (n := n) hr
  linarith only [total,extra,base]

end UMP.UnitCost.Complete
