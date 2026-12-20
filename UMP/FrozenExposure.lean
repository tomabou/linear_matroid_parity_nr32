import UMP.FrozenHI

/-!
# The actual exposed coordinate of each shell

A direct proof that the matching's only exposed endpoint in H has level
p_H plus the number of selected real pairs in H. The proof works in the
original coordinates. It uses the laminar intersections to cancel all
nested deadlines, so it does not require a separate contracted path.
-/

namespace UMP.Frozen

open Finset

variable {V F ι : Type*} [DecidableEq V]

def interior (H : Finset V) (E : Finset (V × V)) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ H ∧ e.2 ∈ H

def count (H : Finset V) (E : Finset (V × V)) : ℤ := (interior H E).card

def exposed (H : Finset V) (e : V × V) : V :=
  if e.1 ∈ H then e.1 else e.2

theorem exposed_mem {H : Finset V} {e : V × V} (he : Cross H e) :
    exposed H e ∈ H := by
  by_cases h : e.1 ∈ H
  · simp [exposed,h]
  · have b : e.2 ∈ H := by
      by_contra hn
      exact he (iff_of_false h hn)
    simp [exposed,h,b]

theorem count_eq (H : Finset V) (E : Finset (V × V)) :
    count H E = ∑ e ∈ E, inside H e := by
  unfold count interior inside
  rw [← Finset.sum_filter]
  simp

theorem count_inter (H K : Finset V) (E : Finset (V × V)) :
    count (H ∩ K) E = ∑ e ∈ interior H E, inside K e := by
  have eq : interior (H ∩ K) E = interior K (interior H E) := by
    ext e
    simp only [interior, mem_filter, mem_inter]
    tauto
  rw [← count_eq, count, count, eq]

theorem exit_value {E : Finset (V × V)} {H : Finset V} {e : V × V}
    (hc : boundary H E = 1) (he : e ∈ E) (hx : Cross H e) (f : V → ℤ) :
    (∑ q ∈ E.filter (Cross H), f (exposed H q)) = f (exposed H e) := by
  have card : (E.filter (Cross H)).card = 1 := by unfold boundary at hc; omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp card
  have e' : e ∈ E.filter (Cross H) := mem_filter.mpr ⟨he,hx⟩
  rw [hq, mem_singleton] at e'
  rw [hq, sum_singleton,e']

namespace Chart

variable (D : Chart V)

def bill (H : Finset V) (E : Finset (V × V)) : ℤ :=
  ∑ e ∈ interior H E, D.deadline e.1 e.2

theorem bill_eq (H : Finset V) (E : Finset (V × V)) :
    D.bill H E = count H E * D.d -
      2 * ∑ K ∈ D.cuts, D.weight K * count (H ∩ K) E := by
  unfold bill deadline
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [count_inter, Finset.mul_sum]

theorem level_statistic (H : Finset V) (E : Finset (V × V)) :
    endpointSum E (fun x => hit H x * D.level x) =
      D.bill H E + (∑ e ∈ interior H E, D.slack e) +
        ∑ e ∈ E.filter (Cross H), D.level (exposed H e) := by
  unfold endpointSum bill interior
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : e.1 ∈ H <;> by_cases b : e.2 ∈ H <;>
    simp [Cross, hit, exposed, slack, a, b]

variable {D : Chart V} {S : Support V} {M : Finset (V × V)}

section Matching

variable [Fintype V]

theorem Admissible.interior_count (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : D.Tight M) {H : Finset V} (hH : H ∈ D.cuts) :
    count H M = count H S.real + count H S.dummy := by
  have a := matching_statistic hs.cover hm (hit H)
  have b : (∑ x ∈ S.singles, hit H x) = 0 :=
    sum_eq_zero fun x hx => by simp [hit, hs.outside H hH x hx]
  rw [b, endpoint_cut, endpoint_cut, endpoint_cut, ht.2 H hH,
    boundary_zero (hs.no_split H hH), hs.one_split H hH] at a
  rw [count_eq, count_eq, count_eq]
  omega

theorem Admissible.intersection_count (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : D.Tight M) (hl : D.Laminar) {H K : Finset V} (hH : H ∈ D.cuts)
    (hK : K ∈ D.cuts) :
    count (H ∩ K) M = count (H ∩ K) S.real + count (H ∩ K) S.dummy := by
  by_cases hn : (H ∩ K).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    rcases hl H hH K hK x h₁ h₂ with a | b
    · rw [Finset.inter_eq_left.mpr a]
      exact hs.interior_count hm ht hH
    · rw [Finset.inter_eq_right.mpr b]
      exact hs.interior_count hm ht hK
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, count, interior]

/-- Every deadline contribution from a deeper nested cut cancels, including
when its bud is shared with H. -/
theorem Admissible.interior_bill (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : D.Tight M) (hl : D.Laminar) {H : Finset V} (hH : H ∈ D.cuts) :
    D.bill H M = D.bill H S.real + D.bill H S.dummy := by
  have aux : (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) M) =
      (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) S.real) +
      (∑ K ∈ D.cuts, D.weight K * count (H ∩ K) S.dummy) := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun K hK => by rw [hs.intersection_count hm ht hl hH hK, mul_add]
  rw [bill_eq, bill_eq, bill_eq, aux, hs.interior_count hm ht hH]
  ring

/-- The exposure law holds for actual endpoint labels. The only dummy
boundary edge supplies the initial tip level. -/
theorem Admissible.exposure (hs : D.Admissible S) (hm : Matches S.vertices M)
    (ht : D.Tight M) (hl : D.Laminar) {H : Finset V} (hH : H ∈ D.cuts)
    {e p : V × V} (he : e ∈ M) (hx : Cross H e)
    (hp : p ∈ S.dummy) (hpx : Cross H p) :
    D.level (exposed H e) = D.level (exposed H p) + count H S.real := by
  have b := matching_statistic hs.cover hm (fun x => hit H x * D.level x)
  have single : (∑ x ∈ S.singles, hit H x * D.level x) = 0 :=
    sum_eq_zero fun x hx => by simp [hs.source x hx]
  have noReal : S.real.filter (Cross H) = ∅ :=
    filter_eq_empty_iff.mpr (hs.no_split H hH)
  have matchSlack : (∑ q ∈ interior H M, D.slack q) = 0 :=
    sum_eq_zero fun q hq => ht.1 q (mem_filter.mp hq).1
  have dummySlack : (∑ q ∈ interior H S.dummy, D.slack q) = 0 :=
    sum_eq_zero fun q hq => hs.dummy_levels q (mem_filter.mp hq).1
  have realSlack : (∑ q ∈ interior H S.real, D.slack q) = count H S.real := by
    rw [Finset.sum_congr (rfl : interior H S.real = interior H S.real) (fun q hq => hs.real_levels q (mem_filter.mp hq).1)]
    simp [count]
  rw [single, level_statistic, level_statistic, level_statistic, noReal, sum_empty,
    matchSlack, dummySlack, realSlack, hs.interior_bill hm ht hl hH,
    exit_value (ht.2 H hH) he hx, exit_value (hs.one_split H hH) hp hpx] at b
  omega

/-- Consequently all nonzero signed terms of one shortest determinant
use the same exposure level, even when their endpoint labels differ. -/
theorem Admissible.term_exposure [Fintype ι] [DecidableEq ι] [CommRing F]
    {L : Selection V ι} {A : V → V → F} {s : ℕ}
    (h : D.Admissible S) (hA : D.Feasible A) (hl : D.Laminar)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d) {σ : Equiv.Perm ι} (ht : L.term A σ ≠ 0)
    {H : Finset V} (hH : H ∈ D.cuts) {p : V × V} (hp : p ∈ S.dummy) (hpx : Cross H p) :
    ∃ e ∈ L.edges σ, Cross H e ∧
      D.level (exposed H e) = D.level (exposed H p) + count H S.real := by
  have t := (h.term_equality hA hL hs ht).2.mp hlen
  obtain ⟨e, ⟨he,hx⟩, _⟩ := t.unique_crossing hH
  have hm : Matches S.vertices (L.edges σ) := hL ▸ L.matches_vertices σ
  exact ⟨e, he, hx, h.exposure hm t hl hH he hx hp hpx⟩

end Matching
end Chart
end UMP.Frozen
