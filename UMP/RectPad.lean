import UMP.RectCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Zero extension to the first fitting exact block power. -/
namespace UMP.Rect
open Finset Real

variable {F : Type} [CommRing F] {q k m l M L : ℕ}

def pad (M L : ℕ) (X : Matrix (Fin m) (Fin l) F) : Matrix (Fin M) (Fin L) F :=
  table fun i j => if hi : i.val < m then
    if hj : j.val < l then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

theorem pad_mul (hm : m ≤ M) (hl : l ≤ L)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) (i j : Fin m) :
    (pad M L X * pad L M Y) (Fin.castLE hm i) (Fin.castLE hm j) = (X * Y) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) _ _ ?_ ?_
  · intro h hh
    have hn : ¬h.val < l := by
      intro he
      exact hh ⟨⟨h.val,he⟩, rfl⟩
    simp [pad, hn]
  · intro h
    simp [pad]

theorem outer_bound (hq : 2 ≤ q) (m : ℕ) : m ≤ (q^2)^Nat.clog (q^2) m := by
  exact Nat.le_pow_clog (by nlinarith : 1 < q^2) m

theorem inner_bound (hq : 2 ≤ q) (m : ℕ) :
    ⌈√(m:ℝ)⌉₊ ≤ q^Nat.clog (q^2) m := by
  apply Nat.ceil_le.mpr
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h := outer_bound hq m
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h
  exact_mod_cast h

theorem padded_size (hq : 2 ≤ q) (hm : 0 < m) :
    (q^2)^Nat.clog (q^2) m ≤ (q^2)*m := by
  have hb : 1 < q^2 := by nlinarith
  rcases Nat.eq_or_lt_of_le hm with h|h
  · rw [← h, Nat.clog_one_right, pow_zero, Nat.mul_one]
    exact hb.le
  · have he := Nat.pow_pred_clog_lt_self hb h
    have hz : Nat.clog (q^2) m = Nat.clog (q^2) m - 1 + 1 := by
      have := Nat.clog_pos hb h
      omega
    calc
      _ = (q^2)*((q^2)^(Nat.clog (q^2) m - 1)) := by
        conv_lhs => rw [hz, pow_succ']
      _ ≤ _ := Nat.mul_le_mul_left _ he.le

/-- Materializing two padded inputs and cropping the padded output costs at
most a constant times the square of the outer *padded* dimension. -/
def run (R : Seed F q k) (hq : 2 ≤ q)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) : Result F m :=
  let n := Nat.clog (q^2) m
  let W := (q^2)^n
  let H := q^n
  let e := Fin.castLE (outer_bound hq m)
  let Z := evaluate R n (pad W H X) (pad H W Y)
  ⟨table (fun i j => Z.value (e i) (e j)), Z.work + 48 * W^2⟩

theorem run_spec (R : Seed F q k) (hq : 2 ≤ q) (hl : l ≤ ⌈√(m:ℝ)⌉₊)
    (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) :
    (run R hq X Y).value = X * Y ∧
    (run R hq X Y).work = recurrence q k (Nat.clog (q^2) m) +
      48 * ((q^2)^Nat.clog (q^2) m)^2 := by
  have hw := outer_bound hq m
  have hh := hl.trans (inner_bound hq m)
  obtain ⟨hv,he⟩ := evaluate_spec R (Nat.clog (q^2) m)
    (pad _ _ X) (pad _ _ Y)
  constructor
  · ext i j
    simp only [run, table_apply, hv]
    exact pad_mul hw hh X Y i j
  · simp only [run, he]

end UMP.Rect
