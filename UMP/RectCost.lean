import UMP.RectPad
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The cost of repeated use of one fixed finite block algorithm. -/
open Real
namespace UMP.Rect

variable {q k : ℕ} {δ : ℝ}

theorem node_bound (hq : 2 ≤ q) (k n : ℕ) :
    nodeWork q k n ≤ nodeWork q k 0 * ((q^2)^n)^2 := by
  have hx : q^n ≤ (q^2)^n := Nat.pow_le_pow_left (by nlinarith : q ≤ q^2) n
  have hy : 1 ≤ ((q^2)^n)^2 := Nat.one_le_iff_ne_zero.mpr (by have : 0 < q := by omega
                                                              positivity)
  unfold nodeWork
  simp only [pow_zero, mul_one]
  calc
    _ ≤ 2*k*((q^2)^n*(q^2)^n)*(12*(q^3+1)) +
        (((q^2)^(n+1))^2)*(12*(k+1)) + 12*(k+1)*(((q^2)^n)^2) := by
      apply Nat.add_le_add
      · gcongr
      · exact Nat.le_mul_of_pos_right _ hy
    _ = _ := by rw [pow_succ]; ring

private theorem power_step (hq : 2 ≤ q) (hδ : 0 < δ) (n : ℕ) :
    (((q^2)^n)^2 : ℕ) ≤ (((q:ℝ)^2)^(2+δ))^n := by
  have hle : ((q:ℝ)^2)^2 ≤ ((q:ℝ)^2)^(2+δ) := by
    rw [← Real.rpow_natCast _ 2]
    apply Real.rpow_le_rpow_of_exponent_le
    · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    · norm_num
      exact hδ.le
  rw [← pow_mul (q^2), Nat.mul_comm, pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) hle _

/-- Strict slack at one fixed block size gives a geometric margin for the
cost of all linear combinations at every depth. -/
theorem recurrence_bound (hq : 2 ≤ q) (hδ : 0 < δ)
    (hk : (k:ℝ) < ((q:ℝ)^2)^(2+δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (recurrence q k n : ℝ) ≤ C * (((q:ℝ)^2)^(2+δ))^n := by
  let z : ℝ := ((q:ℝ)^2)^(2+δ)
  let u : ℝ := (nodeWork q k 0 : ℝ)
  let C := 12 + u / (z-k)
  have hz : 0 < z - (k:ℝ) := sub_pos.mpr hk
  have hu : 0 ≤ u := by unfold u; positivity
  have hC : 12 ≤ C := le_add_of_nonneg_right (div_nonneg hu hz.le)
  have hmargin : u + k*C ≤ C*z := by
    have he : (C-12)*(z-k) = u := by
      unfold C
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hz.ne']
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro n
  induction n with
  | zero => simpa [recurrence] using hC
  | succ n ih =>
    have hnode : (nodeWork q k n:ℝ) ≤ u * z^n := by
      have ha : (nodeWork q k n : ℝ) ≤ u * (↑(((q^2)^n)^2 : ℕ) : ℝ) := by
        unfold u
        exact_mod_cast node_bound hq k n
      exact ha.trans (mul_le_mul_of_nonneg_left (power_step hq hδ n) hu)
    have hz0 : 0 ≤ z := by unfold z; positivity
    rw [recurrence, Nat.cast_add, Nat.cast_mul]
    calc
      _ ≤ u * z^n + (k:ℝ) * (C * z^n) :=
        add_le_add hnode (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = (u+k*C)*z^n := by ring
      _ ≤ C*z*z^n := mul_le_mul_of_nonneg_right hmargin (by positivity)
      _ = _ := by change _ = C * z^(n+1); ring

theorem padded_power_bound (hq : 2 ≤ q) (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    (((q:ℝ)^2)^(2+δ))^Nat.clog (q^2) m ≤ ((q:ℝ)^2)^(2+δ) * (m:ℝ)^(2+δ) := by
  rw [← Real.rpow_mul_natCast (by positivity), mul_comm (2+δ),
    Real.rpow_natCast_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast padded_size hq hm

/-- A deterministic program with fixed coefficient tables, independent of m
and of the entries of both inputs. -/
def Uniform (F : Type) [CommRing F] (δ : ℝ) : Prop :=
  ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
    ∀ (m l : ℕ), 0 < m → l ≤ ⌈√(m:ℝ)⌉₊ →
    ∀ (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F),
      (run R hq X Y).value = X * Y ∧
      ((run R hq X Y).work:ℝ) ≤ C * (m:ℝ)^(2+δ)

theorem uniform_of_seed {F : Type} [CommRing F] (R : Seed F q k)
    (hq : 2 ≤ q) (hδ : 0 < δ) (hk : (k:ℝ) < ((q:ℝ)^2)^(2+δ)) :
    Uniform F δ := by
  obtain ⟨C,hC,he⟩ := recurrence_bound hq hδ hk
  have hq0 : 0 < q := by omega
  refine ⟨q, k, hq, R, (C+48)*((q:ℝ)^2)^(2+δ), by positivity, ?_⟩
  intro m l hm hl X Y
  obtain ⟨hv, hw⟩ := run_spec R hq hl X Y
  refine ⟨hv, ?_⟩
  rw [hw, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  let n := Nat.clog (q^2) m
  calc
    _ ≤ C * (((q:ℝ)^2)^(2+δ))^n + 48 * (((q:ℝ)^2)^(2+δ))^n :=
      add_le_add (he n) (mul_le_mul_of_nonneg_left (power_step hq hδ n) (by norm_num))
    _ = (C+48) * (((q:ℝ)^2)^(2+δ))^n := by ring
    _ ≤ (C+48) * (((q:ℝ)^2)^(2+δ) * (m:ℝ)^(2+δ)) :=
      mul_le_mul_of_nonneg_left (padded_power_bound hq hδ hm) (by positivity)
    _ = _ := by ring

end UMP.Rect
