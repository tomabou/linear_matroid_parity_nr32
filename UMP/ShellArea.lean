import UMP.ShellBank
import UMP.ShellPublish
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
# Area accounting for two-sided updates (§5.7)

The underlying cells can be raw entry pairs or (generator birth, target)
pairs. Cells can be reused by several disjoint roles. Each use has an owner
which is determined by the cell and a local tag which is injective on
simultaneous uses with the same owner. This form permits repeated views on
ancestors but forbids charging a sibling interaction to an ancestor view.
-/
namespace UMP.Shell

variable {A I G : Type*}

/-- Count the cells by their owners. No rank bound on the number of owners. -/
theorem count_owned [DecidableEq A] (U : Finset A) (I₀ : Finset I)
    (cells : I → Finset A) (hU : ∀ i ∈ I₀, cells i ⊆ U)
    (owner : A → G) (place : I → G)
    (owns : ∀ i ∈ I₀, ∀ a ∈ cells i, place i = owner a)
    {m : ℕ} (tag : A → I → Fin m)
    (unique : ∀ a ∈ U, ∀ i ∈ I₀, ∀ j ∈ I₀, a ∈ cells i → a ∈ cells j →
      place i = place j → tag a i = tag a j → i = j) :
    ∑ i ∈ I₀, (cells i).card ≤ U.card * m := by
  calc
    _ = ∑ i ∈ I₀, ∑ a ∈ U, if a ∈ cells i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.card_filter, Finset.filter_mem_eq_of_subset (hU i hi)]
    _ = ∑ a ∈ U, ∑ i ∈ I₀, if a ∈ cells i then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ U, m := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.card_filter, ← Finset.card_fin m]
      apply Finset.card_le_card_of_injOn (tag a)
      · intro i _
        exact Finset.mem_univ _
      · intro i hi j hj he
        obtain ⟨hi₀,hai⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj₀,haj⟩ := Finset.mem_filter.mp hj
        exact unique a ha i hi₀ j hj₀ hai haj
          ((owns i hi₀ a hai).trans (owns j hj₀ a haj).symm) he
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

/-- In particular, a birth into disjoint current components pays only the
total eligible opposite width. -/
theorem disjoint_entries [DecidableEq A] (U : Finset A) (I₀ : Finset I)
    (cells : I → Finset A) (hU : ∀ i ∈ I₀, cells i ⊆ U)
    (disj : ∀ i ∈ I₀, ∀ j ∈ I₀, ∀ a ∈ cells i, a ∈ cells j → i = j) :
    ∑ i ∈ I₀, (cells i).card ≤ U.card := by
  have h := count_owned U I₀ cells hU (fun _ => ()) (fun _ => ())
    (fun _ _ _ _ => rfl) (m := 1) (fun _ _ => 0)
    (fun a _ i hi j hj hai haj _ _ => disj i hi j hj a hai haj)
  simpa only [Nat.mul_one] using h

variable {B : Type*} [DecidableEq A] [DecidableEq B]

/-- The row and column histories are actual order-preserving partitions.
B₀ bounds the number of grouped terminal bins, not the raw capacities. -/
structure Stripe (A B : Type*) [DecidableEq A] [DecidableEq B] (B₀ : ℕ) where
  row : List A
  col : List B
  rUnique : row.Nodup
  cUnique : col.Nodup
  rt : Split
  ct : Split
  rn : ℕ
  cn : ℕ
  rows : Paths row rt rn
  cols : Paths col ct cn
  rBound : rt.bins ≤ B₀
  cBound : ct.bins ≤ B₀

namespace Stripe
variable {B₀ : ℕ}

/-- Factor two allows one additional deactivation pass per entry. The term
2n includes installation/removal of the singletons (forced units). -/
def scans (s : Stripe A B B₀) : ℕ :=
  2*((adj s.row).card + s.rn + 2*s.row.length) * s.col.length +
  2*((adj s.col).card + s.cn + 2*s.col.length) * s.row.length

def cells (s : Stripe A B B₀) : Finset (A × B) := s.row.toFinset ×ˢ s.col.toFinset

theorem area (s : Stripe A B B₀) : s.cells.card = s.row.length * s.col.length := by
  simp only [cells,Finset.card_product,List.toFinset_card_of_nodup s.rUnique,
    List.toFinset_card_of_nodup s.cUnique]

theorem scan_bound (s : Stripe A B B₀) :
    s.scans ≤ (16*B₀.log2 + 56) * s.cells.card := by
  rw [area]
  unfold scans
  have h₁ := Nat.mul_le_mul_right s.col.length (s.rows.total s.rBound)
  have h₂ := Nat.mul_le_mul_right s.row.length (s.cols.total s.cBound)
  grind

/-- Add the comparison work of the same stripe. Storage for comparison
columns uses static weight 1+a. In this lemma a nonempty row side allows the
unit part to be absorbed in the area. -/
theorem with_comparisons (s : Stripe A B B₀) (hn : 0 < s.row.length)
    {t : Split} {fresh work : ℕ}
    (hr : Bank.Run (Bank.initial s.row.length s.col.length) t fresh work)
    (hm : t.weight = (1+s.row.length)*s.col.length) (hb : t.bins ≤ B₀)
    (hf : fresh ≤ s.scans) :
    s.scans + work + t.moves + 2*t.weight ≤
      (72*B₀.log2 + 250)*s.cells.card := by
  have hw : t.weight ≤ 2*s.cells.card := by
    rw [s.area,hm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₁ := hr.charge_bins (Nat.le_of_eq hm.symm) hb
  have h₂ := Nat.mul_le_mul_left (4*B₀.log2 + 13) hw
  have h₃ := s.scan_bound
  grind

/-- Every eligibility rectangle is owned once per tag. Summation charges
the two-sided *edit history*, not just the area of one snapshot. -/
theorem total_scans (X : Finset A) (Y : Finset B) (I₀ : Finset I)
    (s : I → Stripe A B B₀) (hX : ∀ i ∈ I₀, (s i).row.toFinset ⊆ X)
    (hY : ∀ i ∈ I₀, (s i).col.toFinset ⊆ Y)
    (owner : A × B → G) (place : I → G)
    (owns : ∀ i ∈ I₀, ∀ a ∈ (s i).cells, place i = owner a)
    {m : ℕ} (tag : A × B → I → Fin m)
    (unique : ∀ a ∈ X ×ˢ Y, ∀ i ∈ I₀, ∀ j ∈ I₀, a ∈ (s i).cells → a ∈ (s j).cells →
      place i = place j → tag a i = tag a j → i = j) :
    ∑ i ∈ I₀, (s i).scans ≤ (16*B₀.log2 + 56) * (X.card * Y.card * m) := by
  have h := count_owned (X ×ˢ Y) I₀ (fun i => (s i).cells)
    (fun i hi => Finset.product_subset_product (hX i hi) (hY i hi)) owner place owns tag unique
  rw [Finset.card_product] at h
  calc
    _ ≤ ∑ i ∈ I₀, (16*B₀.log2 + 56) * (s i).cells.card :=
        Finset.sum_le_sum (fun i _ => (s i).scan_bound)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ h

end Stripe
end UMP.Shell
