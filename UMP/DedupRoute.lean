import UMP.Dedup
import UMP.Metric
import Mathlib.Data.Nat.Log

/-!
# Lifting a shortest-gain execution across the initial compression

An original competitor might use a different label for a retained word.
Packing its labels can only shorten the distance to the current selection.
This controls shortest gains on the original instance, including the traces
used to index the phase budgets.
-/

namespace UMP.Dedup

variable {F : Type} {r n m : ℕ} {A : PairMatrix F r n}

theorem distance_image_le (g : Fin n → Fin m) (s t : Selection n) :
    distance (s.image g) (t.image g) ≤ distance s t := by
  have side (a b : Selection n) : (a.image g \ b.image g).card ≤ (a \ b).card := by
    apply le_trans _ (Finset.card_image_le (s := a \ b) (f := g))
    apply Finset.card_le_card
    intro j hj
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image_of_mem g (Finset.mem_sdiff.mpr
      ⟨hi, fun he => hb (Finset.mem_image_of_mem g he)⟩)
  exact Nat.add_le_add (side s t) (side t s)

namespace Compression

variable (c : Compression A m) {s t : Selection m} {l : List (Selection m)}

@[simp] theorem pack_lift (s : Selection m) : (c.lift s).image c.pack = s := by
  rw [c.lift_eq_image, Finset.image_image, c.pack_rep.id, Finset.image_id]

@[simp] theorem lift_empty : c.lift ∅ = ∅ := Finset.map_empty _

theorem lift_distance (s t : Selection m) : distance (c.lift s) (c.lift t) = distance s t := by
  apply le_antisymm
  · rw [c.lift_eq_image, c.lift_eq_image]
    exact distance_image_le _ _ _
  · simpa only [c.pack_lift] using distance_image_le c.pack (c.lift s) (c.lift t)

theorem lift_lengths (s : Selection m) (l : List (Selection m)) :
    lengths (c.lift s) (l.map c.lift) = lengths s l := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih =>
    funext i
    rw [List.map_cons, lengths, lengths, List.length_map, c.lift_distance, ih]

variable [Field F]

theorem lift_gain (h : Gain c.reduced s t) : Gain A (c.lift s) (c.lift t) := by
  exact ⟨(c.lift_independent h.1).1, by rw [c.lift_card, c.lift_card, h.2]⟩

theorem lift_shortest (h : Shortest c.reduced s t) :
    Shortest A (c.lift s) (c.lift t) := by
  refine ⟨c.lift_gain h.1, fun u hu => ?_⟩
  obtain ⟨hi, hc⟩ := c.pack_independent hu.1
  have hg : Gain c.reduced s (u.image c.pack) :=
    ⟨hi, by rw [hc, hu.2, c.lift_card]⟩
  have hd := distance_image_le c.pack (c.lift s) u
  rw [c.pack_lift] at hd
  rw [c.lift_distance]
  exact (h.2 _ hg).trans hd

theorem lift_route (h : Route c.reduced s l t) :
    Route A (c.lift s) (l.map c.lift) (c.lift t) := by
  induction h with
  | halt hi hn =>
    have ho := c.lift_optimal ((optimal_iff_no_gain hi).mpr hn)
    exact Route.halt ho.1 ((optimal_iff_no_gain ho.1).mp ho)
  | advance hi hs _ ih =>
    exact Route.advance (c.lift_independent hi).1 (c.lift_shortest hs) ih

theorem from_empty (h : Route c.reduced ∅ l t) :
    Route A ∅ (l.map c.lift) (c.lift t) ∧
    lengths ∅ (l.map c.lift) = lengths ∅ l ∧
    ∀ d, Cost.multiplicity r (lengths ∅ (l.map c.lift)) d =
      Cost.multiplicity r (lengths ∅ l) d := by
  have hr := c.lift_route h
  have hd := c.lift_lengths ∅ l
  rw [c.lift_empty] at hr hd
  exact ⟨hr, hd, fun _ => by rw [hd]⟩

end Compression

/-- Bit budget on the reduced number of column labels. -/
theorem Compression.bits [Field F] [Fintype F] (c : Compression A m) :
    Nat.log 2 (2 * m + 2) ≤ 2 + Nat.clog 2 (Fintype.card F) * (2 * r) := by
  have hq : Fintype.card F ≤ 2 ^ Nat.clog 2 (Fintype.card F) :=
    Nat.le_pow_clog (by decide) _
  have hm := c.alphabet_bound.trans (Nat.pow_le_pow_left hq (2 * r))
  have h : 2 * m + 2 ≤ 2 ^ (2 + Nat.clog 2 (Fintype.card F) * (2 * r)) := by
    rw [Nat.pow_add, Nat.pow_mul]
    have hp : 0 < (2 ^ Nat.clog 2 (Fintype.card F)) ^ (2 * r) := by positivity
    omega
  exact (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow (by decide) _)

/-- A solver's reduced-size estimate and preprocessing count combine with
a single dimension-independent change in the multiplicative constant. -/
theorem total_bound {q : ℕ} (σ : F ≃ Fin q) (A : PairMatrix F r n)
    (hr : 0 < r) (s : Selection (count σ A)) {K ε main : ℝ}
    (hK : 0 ≤ K) (he : 0 ≤ ε)
    (hmain : main ≤ K * (↑(2 * count σ A) : ℝ) * (r : ℝ) ^ ((3 : ℝ) / 2 + ε)) :
    (work σ A s : ℝ) + main ≤
      ((q : ℝ) + 8 + K) * (↑(2 * n) : ℝ) * (r : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  have hw : (work σ A s : ℝ) ≤ ((q : ℝ) + 8) * (↑(2 * n) : ℝ) * r := by
    exact_mod_cast work_bound σ A hr s
  have hm : (↑(2 * count σ A) : ℝ) ≤ (↑(2 * n) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (compression σ A).count_le
  have hp : (r : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
    apply le_trans (Real.rpow_one (r : ℝ)).symm.le
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)
  rw [add_mul ((q : ℝ) + 8), add_mul]
  exact add_le_add (hw.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    (hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK)
      (by positivity)))

end UMP.Dedup

