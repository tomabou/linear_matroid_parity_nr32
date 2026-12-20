import UMP.Run
import UMP.CostSum

/-!
# Deficit, monotonicity and non-reuse

The only geometric hypothesis here is the multi-step distance bound.
The development uses symmetric differences of the actual selections.
-/

namespace UMP

open scoped symmDiff

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
variable {s t u v : Selection n}

/-- A comparison with *any* larger independent selection. -/
def Comparison (A : PairMatrix F r n) : Prop :=
  ∀ ⦃s t u⦄, Independent A s → Shortest A s t → Independent A u → s.card ≤ u.card →
    (u.card - s.card) * distance s t ≤ distance s u

theorem distance_card (s t : Selection n) : distance s t = (s ∆ t).card := by
  have h : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint h]
  rfl

theorem distance_overlap (s t : Selection n) :
    distance s t + 2 * (s ∩ t).card = s.card + t.card := by
  have a := Finset.card_sdiff_add_card_inter s t
  have b := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at b
  unfold distance
  omega

theorem distance_triangle_exact (s t u : Selection n) :
    distance s u + 2 * ((s ∆ t) ∩ (t ∆ u)).card = distance s t + distance t u := by
  have h := distance_overlap (s ∆ t) (t ∆ u)
  rw [distance_card, symmDiff_assoc, symmDiff_symmDiff_cancel_left] at h
  simpa only [distance_card] using h

theorem Comparison.deficit (ha : Comparison A) (hs : Independent A s) (ht : Shortest A s t)
    (hu : Independent A u) (hc : s.card ≤ u.card) :
    (u.card - s.card) * (distance s t + 1) ≤ r := by
  have hp := ha hs ht hu hc
  have := hu.bound
  have := distance_overlap s u
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The chart opened at s still has cumulative distance k*d. -/
structure Phase (A : PairMatrix F r n) (s t : Selection n) (k d : ℕ) : Prop where
  start : Independent A s
  current : Independent A t
  first : ∃ v, Shortest A s v ∧ distance s v = d
  count : t.card = s.card + k
  exactDist : distance s t = k * d

namespace Phase

variable {k d : ℕ}

theorem openAt (hs : Independent A s) (ht : Shortest A s t) : Phase A s s 0 (distance s t) :=
  ⟨hs, hs, ⟨t, ht, rfl⟩, by simp, by simp [distance]⟩

theorem reuse (ha : Comparison A) (h : Phase A s t k d) (hu : Gain A t u) :
    d + 2 * ((s ∆ t) ∩ (t ∆ u)).card ≤ distance t u := by
  obtain ⟨v,hv,hv'⟩ := h.first
  have hc := h.count
  have hu' := hu.2
  have hb := ha h.start hv hu.1 (by omega)
  rw [hv', show u.card - s.card = k+1 by omega, Nat.succ_mul] at hb
  have htri := distance_triangle_exact s t u
  rw [h.exactDist] at htri
  omega

theorem append (ha : Comparison A) (h : Phase A s t k d) (hu : Gain A t u)
    (hd : distance t u = d) :
    Disjoint (s ∆ t) (t ∆ u) ∧ Phase A s u (k+1) d ∧ Shortest A t u := by
  have hh := h.reuse ha hu
  have hc : ((s ∆ t) ∩ (t ∆ u)).card = 0 := by omega
  refine ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc),
    ⟨h.start, hu.1, h.first, ?_, ?_⟩, hu, ?_⟩
  · rw [hu.2, h.count, Nat.add_assoc]
  · have htri := distance_triangle_exact s t u
    rw [h.exactDist, hd, hc] at htri
    rw [Nat.succ_mul]
    omega
  · intro v hv
    have := h.reuse ha hv
    omega

theorem strictly_later (ha : Comparison A) (h : Phase A s t k d)
    (closed : ∀ u, Gain A t u → distance t u ≠ d) (hu : Gain A t u) :
    d < distance t u := by
  have := h.reuse ha hu
  have := closed u hu
  omega

theorem size (h : Phase A s t k d) : k * d ≤ r := by
  have := distance_overlap s t
  have := h.start.bound
  have := h.current.bound
  rw [← h.exactDist]
  omega

end Phase

theorem Comparison.mono (ha : Comparison A) (hs : Independent A s)
    (ht : Shortest A s t) (hu : Gain A t u) : distance s t ≤ distance t u := by
  have h := ((Phase.openAt hs ht).append ha ht.1 rfl).2.1.reuse ha hu
  omega

/-- The lengths are indexed by remaining deficit, hence addressed from the end. -/
def lengths (s : Selection n) : List (Selection n) → ℕ → ℕ
  | [], _ => 0
  | t :: rest, q => if q = rest.length + 1 then distance s t else lengths t rest q

variable {l : List (Selection n)}

theorem lengths_outside (s : Selection n) (l : List (Selection n)) (q : ℕ)
    (h : l.length < q) : lengths s l q = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih =>
    rw [List.length_cons] at h
    rw [lengths, ite_eq_right (by omega), ih t (by omega)]

theorem Route.deficit (h : Route A s l u) (ha : Comparison A) :
    Cost.Deficit r (lengths s l) := by
  induction h with
  | halt => intro q _; simp [lengths]
  | @advance s t u l hi step rest ih =>
    intro q hq
    rw [lengths]
    split
    · next he =>
        have hcu := rest.length
        have hct := step.1.2
        have hd := ha.deficit hi step rest.optimal.1 (by omega)
        rw [show u.card - s.card = q by omega, Nat.mul_add, Nat.mul_one] at hd
        omega
    · exact ih q hq

theorem Route.work (h : Route A s l u) (ha : Comparison A) :
    ∑ q ∈ Finset.Icc 1 r, (lengths s l q : ℝ) ≤ r * Cost.logFactor r :=
  Cost.length_sum_bound (h.deficit ha)

end UMP
