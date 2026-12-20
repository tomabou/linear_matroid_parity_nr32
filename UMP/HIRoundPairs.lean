import UMP.HIRoundMeter

/-!
# Rectangular bound for synchronized pair tests

For each level pair in an upper scan, sort the levels by parity. The
resulting map into even × odd is injective over all rounds jointly.
Grow scans merely need a prefix budget at each parity.
-/

namespace UMP.HI.Model.Span

open Finset Meter

def levels (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range k).sigma fun j => range (j+1)

def orient (z : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
  let p := z.1+1+z.2
  let q := 2*z.1+1-p
  if p%2 = 0 then (p,q) else (q,p)

theorem orient_inj (k : ℕ) : Set.InjOn orient ↑(levels k) := by
  rintro ⟨j,a⟩ hj ⟨l,b⟩ hl he
  simp only [levels, mem_coe, mem_sigma, mem_range] at hj hl
  simp only [orient] at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he <;>
    obtain ⟨rfl,rfl⟩ : j = l ∧ a = b := by omega
  all_goals rfl

def parity (k e : ℕ) := (range (2*k+1)).filter fun i => i%2 = e

theorem orient_subset (k : ℕ) :
    (levels k).image orient ⊆ parity k 0 ×ˢ parity k 1 := by
  intro y hy
  obtain ⟨⟨j,a⟩,hj,rfl⟩ := mem_image.mp hy
  simp only [levels, mem_sigma, mem_range] at hj
  simp only [parity, orient]
  split <;> simp only [mem_product, mem_filter, mem_range] <;> omega

def total (k e : ℕ) (x : Sizes) := ∑ i ∈ parity k e, x i

theorem upper_sum (k : ℕ) (x : Sizes) :
    ∑ j ∈ range k, upperCost j x ≤ total k 0 x * total k 1 x := by
  let f : ℕ × ℕ → ℕ := fun z => x z.1 * x z.2
  calc
    _ = ∑ z ∈ (levels k).image orient, f z := by
      rw [sum_image (orient_inj k)]
      unfold levels
      rw [sum_sigma]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro a _
      simp only [f, orient]
      split
      · rfl
      · exact Nat.mul_comm _ _
    _ ≤ ∑ z ∈ parity k 0 ×ˢ parity k 1, f z :=
      sum_le_sum_of_subset (orient_subset k)
    _ = _ := by rw [sum_product, total, total, sum_mul_sum]

theorem lower_sum {c : ℕ → ℕ} {r n k : ℕ} (x : Sizes)
    (ce : ∀ j, j%2 = 0 → c j ≤ n) (co : ∀ j, j%2 = 1 → c j ≤ r) :
    ∑ j ∈ range (k+1), x j * c j ≤ total k 0 x * n + total k 1 x * r := by
  rw [← sum_filter_add_sum_filter_not _ (fun j => j%2 = 0), total, total, sum_mul, sum_mul]
  apply Nat.add_le_add
  · refine le_trans (b := ∑ j ∈ (range (k+1)).filter (fun j => j%2 = 0), x j * n)
      (sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (ce i (mem_filter.mp hi).2))) ?_
    apply sum_le_sum_of_subset
    intro j hj
    simp only [parity, mem_filter, mem_range] at *
    omega
  · refine le_trans (b := ∑ j ∈ (range (k+1)).filter (fun j => ¬ j%2 = 0), x j * r) ?_ ?_
    · apply sum_le_sum
      intro i hi
      have a := (mem_filter.mp hi).2
      exact Nat.mul_le_mul_left _ (co i (by omega))
    · apply sum_le_sum_of_subset
      intro j hj
      simp only [parity, mem_filter, mem_range] at *
      omega

theorem rounds_sum {c : ℕ → ℕ} {r n k : ℕ} (x : Sizes)
    (ce : ∀ j, j%2 = 0 → c j ≤ n) (co : ∀ j, j%2 = 1 → c j ≤ r) :
    roundsCost c k x + x k * c k ≤ total k 0 x * n + total k 1 x * r + total k 0 x * total k 1 x := by
  have l := lower_sum (k := k) x ce co
  have h := upper_sum k x
  rw [sum_range_succ] at l
  simp only [roundsCost, roundCost, sum_add_distrib]
  omega

variable {S V : Type} {m : Model S V} {b : Span m}

theorem AppendOnly.tests (mono : b.AppendOnly) (p : Prefix m) (k : ℕ) (s : S)
    {r n a d : ℕ} (ce : ∀ j, j%2 = 0 → p.size j ≤ n) (co : ∀ j, j%2 = 1 → p.size j ≤ r)
    (even : total k 0 (b.limit (m.freeze k s).state) ≤ a*r)
    (odd : total k 1 (b.limit (m.freeze k s).state) ≤ d*n) :
    (b.countFreeze p k s).2 ≤ (a+d+a*d)*n*r := by
  have hs := (mono.freeze p k s).2
  rw [countFreeze_val] at hs
  refine (hs.trans (rounds_sum _ ce co)).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ even)
    (Nat.mul_le_mul_right _ odd)) (Nat.mul_le_mul even odd)).trans ?_
  exact le_of_eq (by ring)

end UMP.HI.Model.Span
