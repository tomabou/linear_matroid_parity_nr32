import UMP.FrozenExposure
import UMP.ShellChainWidth

/-!
# Counting the actual sides of a frozen single-crossing term

The matching may be any nonzero term, even if the determinant vanishes.
We take the signed imbalance on one side. Internal contact and auxiliary
edges have zero mass. Real pairs have mass ±2. This also treats the
signed matching behind any cofactor with one open end.
-/
namespace UMP.Shell.ChainWidth

open Finset Frozen

variable {V : Type} [DecidableEq V] {M : Finset (V × V)} {H : Finset V}
  {b : V → Bool} {S : Support V} {e p : V × V}

def bit (b : V → Bool) (x : V) : ℕ := if b x then 1 else 0

omit [DecidableEq V] in
theorem bit_bound (b : V → Bool) (x : V) : bit b x ≤ 1 := by
  unfold bit
  split <;> omega

def signed (b : V → Bool) (H : Finset V) (x : V) : ℤ :=
  hit H x * (2 * (bit b x : ℤ) - 1)

def side (b : V → Bool) (H : Finset V) (M : Finset (V × V)) :=
  (interior H M).filter fun q => b q.1 = true

theorem opposite (bi : ∀ q ∈ interior H M, b q.1 ≠ b q.2) (one : boundary H M = 1)
    (m : e ∈ M) (xe : Cross H e) :
    endpointSum M (signed b H) = 2 * (bit b (exposed H e) : ℤ) - 1 := by
  have eq := exit_value one m xe (fun x => 2 * (bit b x : ℤ) - 1)
  rw [← eq,sum_filter,endpointSum]
  apply sum_congr rfl
  intro q hq
  have diff : q.1 ∈ H → q.2 ∈ H → b q.1 ≠ b q.2 :=
    fun a c => bi q (mem_filter.mpr ⟨hq,a,c⟩)
  by_cases left : q.1 ∈ H <;> by_cases right : q.2 ∈ H <;>
    cases l : b q.1 <;> cases r : b q.2 <;>
    simp [signed,hit,bit,Cross,exposed,left,right,l,r] at diff ⊢

theorem same (mono : ∀ q ∈ M, b q.1 = b q.2) (whole : ∀ q ∈ M, ¬Cross H q) :
    endpointSum M (signed b H) =
       4 * ((side b H M).card : ℤ) - 2 * ((interior H M).card : ℤ) := by
  have calcSide : ∑ q ∈ interior H M, (if b q.1 then (1:ℤ) else 0) =
      ((side b H M).card : ℤ) := by rw [← sum_filter]; simp [side]
  have calcTotal : ∑ _q ∈ interior H M, (1:ℤ) =
      ((interior H M).card : ℤ) := by simp
  rw [← calcSide,← calcTotal,interior,sum_filter,sum_filter,mul_sum,mul_sum,
    ← sum_sub_distrib,endpointSum]
  apply sum_congr rfl
  intro q hq
  have ins : q.1 ∈ H ↔ q.2 ∈ H := not_not.mp (whole _ hq)
  by_cases right : q.2 ∈ H <;> cases l : b q.2 <;>
    simp [signed,bit,hit,ins,right,mono _ hq,l]

variable [Fintype V]

theorem count_term (cover : S.Covers) (mat : Matches S.vertices M)
    (out : ∀ x ∈ S.singles, x ∉ H) (whole : ∀ q ∈ S.real, ¬ Cross H q)
    (split : boundary H S.dummy = 1) (one : boundary H M = 1)
    (bi : ∀ q ∈ interior H M, b q.1 ≠ b q.2) (aux : ∀ q ∈ S.dummy, b q.1 ≠ b q.2)
    (mono : ∀ q ∈ S.real, b q.1 = b q.2)
    (m : e ∈ M) (xe : Cross H e) (mp : p ∈ S.dummy) (xp : Cross H p) :
    2 * (side b H S.real).card + bit b (exposed H p) =
      (interior H S.real).card + bit b (exposed H e) := by
  have h := matching_statistic cover mat (signed b H)
  have roots : ∑ x ∈ S.singles, signed b H x = 0 :=
    sum_eq_zero fun x hx => by simp [signed,hit,out x hx]
  rw [opposite bi one m xe,roots,same mono whole,opposite (fun q h => aux q (mem_filter.mp h).1) split mp xp] at h
  omega

/-- The chain prefix of a frozen term uses exactly the real pairs of the
counted side, including every step with zero attainable intermediate space. -/
theorem frozen_prefix {D : Chart V} (a : D.Admissible S)
    (mat : Matches S.vertices M) (tight : D.Tight M) (lam : D.Laminar)
    (h : H ∈ D.cuts)
    (bi : ∀ q ∈ M, b q.1 ≠ b q.2) (aux : ∀ q ∈ S.dummy, b q.1 ≠ b q.2)
    (mono : ∀ q ∈ S.real, b q.1 = b q.2)
    (m : e ∈ M) (xe : Cross H e) (mp : p ∈ S.dummy) (xp : Cross H p) :
    let L := (interior H S.real).card
    let t := bit b (exposed H p)
    D.level (exposed H e) = D.level (exposed H p) + L ∧
    (stages t L).card = (side b H S.real).card ∧
    bit b (exposed H e) = (t + L) % 2 := by
  have eq := count_term a.cover mat (a.outside H h) (a.no_split H h)
    (a.one_split H h) (tight.2 H h) (fun q i => bi q (mem_filter.mp i).1) aux mono m xe mp xp
  have u := bit_bound b (exposed H e)
  have t := bit_bound b (exposed H p)
  refine ⟨a.exposure mat tight lam h m xe mp xp,?_⟩
  rw [stages_count _ _ t]
  constructor <;> omega


/- The following local variant of FrozenExposure uses only the internal
slacks. To test a cofactor, close the unmatched position artificially
against the outer bud and keep the unused external dummy pairs. No grade
or side condition is imposed on this artificial edge. -/
section
open Frozen.Chart
variable {D : Chart V}

private theorem inside_count (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : ∀ W ∈ D.cuts, boundary W M = 1) {H : Finset V} (hH : H ∈ D.cuts) :
    count H M = count H S.real + count H S.dummy := by
  have a := matching_statistic hs.cover hm (hit H)
  have b : (∑ x ∈ S.singles, hit H x) = 0 :=
    sum_eq_zero fun x hx => by simp [hit, hs.outside H hH x hx]
  rw [b, endpoint_cut, endpoint_cut, endpoint_cut, ht H hH,
    boundary_zero (hs.no_split H hH), hs.one_split H hH] at a
  rw [count_eq, count_eq, count_eq]
  omega

private theorem inside_intersection (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : ∀ W ∈ D.cuts, boundary W M = 1) (hl : D.Laminar) {H K : Finset V} (hH : H ∈ D.cuts)
    (hK : K ∈ D.cuts) :
    count (H ∩ K) M = count (H ∩ K) S.real + count (H ∩ K) S.dummy := by
  by_cases hn : (H ∩ K).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    rcases hl H hH K hK x h₁ h₂ with a | b
    · rw [Finset.inter_eq_left.mpr a]
      exact inside_count hs hm ht hH
    · rw [Finset.inter_eq_right.mpr b]
      exact inside_count hs hm ht hK
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, count, interior]

/-- Every deadline contribution from a deeper nested cut cancels, including
when its bud is shared with H. -/
private theorem inside_bill (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : ∀ W ∈ D.cuts, boundary W M = 1) (hl : D.Laminar) {H : Finset V} (hH : H ∈ D.cuts) :
    D.bill H M = D.bill H S.real + D.bill H S.dummy := by
  have aux : (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) M) =
      (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) S.real) +
      (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) S.dummy) := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun K hK => by rw [inside_intersection hs hm ht hl hH hK, mul_add]
  rw [bill_eq, bill_eq, bill_eq, aux, inside_count hs hm ht hH]
  ring

/-- The exposure law holds for actual endpoint labels. The only dummy
boundary edge supplies the initial tip level. -/
theorem open_height (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : ∀ W ∈ D.cuts, boundary W M = 1) (hl : D.Laminar) {H : Finset V} (hH : H ∈ D.cuts)
    (zero : ∀ q ∈ interior H M, D.slack q = 0)
    {e p : V × V} (he : e ∈ M) (hx : Cross H e)
    (hp : p ∈ S.dummy) (hpx : Cross H p) :
    D.level (exposed H e) = D.level (exposed H p) + count H S.real := by
  have b := matching_statistic hs.cover hm (fun x => hit H x * D.level x)
  have single : (∑ x ∈ S.singles, hit H x * D.level x) = 0 :=
    sum_eq_zero fun x hx => by simp [hs.source x hx]
  have noReal : S.real.filter (Cross H) = ∅ :=
    filter_eq_empty_iff.mpr (hs.no_split H hH)
  have matchSlack : (∑ q ∈ interior H M, D.slack q) = 0 :=
    sum_eq_zero zero
  have dummySlack : (∑ q ∈ interior H S.dummy, D.slack q) = 0 :=
    sum_eq_zero fun q hq => hs.dummy_levels q (mem_filter.mp hq).1
  have realSlack : (∑ q ∈ interior H S.real, D.slack q) = count H S.real := by
    rw [Finset.sum_congr (rfl : interior H S.real = interior H S.real) (fun q hq => hs.real_levels q (mem_filter.mp hq).1)]
    simp [count]
  rw [single, level_statistic, level_statistic, level_statistic, noReal, sum_empty,
    matchSlack, dummySlack, realSlack, inside_bill hs hm ht hl hH,
    exit_value (ht H hH) he hx, exit_value (hs.one_split H hH) hp hpx] at b
  omega

end

end UMP.Shell.ChainWidth
