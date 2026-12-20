import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# A single genuine edge request for a compressed hub (§7.3)

'Splits G' gives a nonconstant two-way partition **before** a successor
edge is chosen. Every crossing edge solves 'G'. This is stronger than mere
existence of a useful minor and avoids a second recursive request.
Rows may have repeated entrance labels. Active witnesses have different
labels, and an inactive witness keeps the specified row fixed.
-/

namespace UMP.Restore

variable {K R C B : Type*} [Field K]

/-- Ordered signed two-column minor. -/
def minor (a b : C → K) (i j : C) : K := a i * b j - a j * b i

theorem minor_det (a b : C → K) (i j : C) :
    (!![a i, a j; b i, b j]).det = minor a b i j :=
  Matrix.det_fin_two_of _ _ _ _

theorem minor_swap (a b : C → K) (i j : C) :
    minor a b i j = - minor b a i j := by
  unfold minor
  ring

theorem triangular_minor {u v : C → K} {i j : C} (hu : u i ≠ 0)
    (hv : v j ≠ 0) (hz : v i = 0) : minor u v i j ≠ 0 := by
  simpa [minor, hz] using mul_ne_zero hu hv

theorem ratios_differ {a b : C → K} {i j : C} (hi : b i ≠ 0) (hj : b j ≠ 0) :
    a i / b i ≠ a j / b j ↔ minor a b i j ≠ 0 := by
  rw [Ne, div_eq_div_iff hi hj, Ne, minor, sub_eq_zero]

/-- A nonzero two-vector must be independent of one of two independent rows. -/
theorem one_partner {x y u : C → K} {i j : C} (h : minor x y i j ≠ 0)
    (hu : u i ≠ 0 ∨ u j ≠ 0) :
    minor u x i j ≠ 0 ∨ minor u y i j ≠ 0 := by
  by_cases hx : minor u x i j = 0
  · right
    intro hy
    rcases hu with hi | hj
    · apply mul_ne_zero hi h
      calc
        u i * minor x y i j =
            x i * minor u y i j - y i * minor u x i j := by unfold minor; ring
        _ = 0 := by simp [hx, hy]
    · apply mul_ne_zero hj h
      calc
        u j * minor x y i j =
            x j * minor u y i j - y j * minor u x i j := by unfold minor; ring
        _ = 0 := by simp [hx, hy]
  · exact Or.inl hx

/-- A single cut given to the deeper edge search. -/
def Splits (G : C → C → Prop) : Prop :=
  ∃ test : C → Prop, (∃ i j, test i ≠ test j) ∧ ∀ i j, test i ≠ test j → G i j

theorem Splits.of_labels {G : C → C → Prop} (b : C → B)
    (varies : ∃ i j, b i ≠ b j) (step : ∀ i j, b i ≠ b j → G i j) :
    Splits G := by
  obtain ⟨i, j, hij⟩ := varies
  refine ⟨fun k => b i = b k, ⟨i, j, ?_⟩, ?_⟩
  · exact fun he => hij (he.mp rfl)
  · intro k l h
    apply step
    exact fun he => h (congrArg (fun t => b i = t) he)

theorem Splits.mono {G H : C → C → Prop} (h : Splits G)
    (step : ∀ i j, G i j → H i j) : Splits H := by
  obtain ⟨test, hv, htest⟩ := h
  exact ⟨test, hv, fun i j h => step i j (htest i j h)⟩

/-- Connectedness in cut form, for the genuine successor graph restricted
to the chosen component. -/
def CutConnected (E : C → C → Prop) : Prop :=
  ∀ test : C → Prop, (∃ i j, test i ≠ test j) → ∃ i j, E i j ∧ test i ≠ test j

theorem Splits.edge {G E : C → C → Prop} (h : Splits G) (hc : CutConnected E) :
    ∃ i j, E i j ∧ G i j := by
  obtain ⟨test, hv, htest⟩ := h
  obtain ⟨i, j, he, hne⟩ := hc test hv
  exact ⟨i, j, he, htest i j hne⟩

/-- For a rank-one active hub, a mismatch with its reference is enough. -/
theorem inactive_mismatch {u x : C → K} (hx : ∀ i, x i ≠ 0)
    (h : ∃ i j, minor u x i j ≠ 0) :
    Splits (fun i j => minor u x i j ≠ 0) := by
  obtain ⟨i, j, hij⟩ := h
  exact Splits.of_labels (fun v => u v / x v)
    ⟨i, j, (ratios_differ (hx i) (hx j)).mpr hij⟩
    fun v w => (ratios_differ (hx v) (hx w)).mp

/-- Data guaranteed by choosing the first nonzero active row per column. -/
structure Leaders (M : R → C → K) (r : C → R) : Prop where
  hit : ∀ i, M (r i) i ≠ 0
  indep : ∀ i j, r i ≠ r j → minor (M (r i)) (M (r j)) i j ≠ 0

theorem leaders_of_first [LinearOrder R] {M : R → C → K} {r : C → R}
    (h : ∀ i, M (r i) i ≠ 0) (first : ∀ i a, M a i ≠ 0 → r i ≤ a) :
    Leaders M r := by
  refine ⟨h, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hzero : M (r i) j = 0 := by
      by_contra hn
      exact (not_le_of_gt hlt) (first j _ hn)
    simpa [minor, hzero] using mul_ne_zero (h i) (h j)
  · have hzero : M (r j) i = 0 := by
      by_contra hn
      exact (not_le_of_gt hgt) (first i _ hn)
    exact triangular_minor (h i) (h j) hzero

/-- A concrete first row for a finite active row set. -/
def firstRow [DecidableEq K] [LinearOrder R] [Fintype R] (M : R → C → K)
    (h : ∀ i, ∃ a, M a i ≠ 0) (i : C) : R :=
  (Finset.univ.filter (fun a => M a i ≠ 0)).min' (by
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

theorem firstRow_leaders [DecidableEq K] [LinearOrder R] [Fintype R]
    (M : R → C → K) (h : ∀ i, ∃ a, M a i ≠ 0) :
    Leaders M (firstRow M h) := by
  apply leaders_of_first
  · intro i
    unfold firstRow
    have hs : (Finset.univ.filter (fun a => M a i ≠ 0)).Nonempty := by
      obtain ⟨a, ha⟩ := h i
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
  · intro i a ha
    unfold firstRow
    exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

/-- Rank at least two, given by a current obstruction. -/
def TwoRows (M : R → C → K) : Prop :=
  ∃ a b i j, minor (M a) (M b) i j ≠ 0

/-- The output row is one of the two first representatives, or it pairs
independently with both the requested row and the first representative.
The latter clause is needed to respect different entrance labels. -/
def Partner (M : R → C → K) (r : C → R) (u : C → K) (i j : C) : Prop :=
  ∃ a, minor u (M a) i j ≠ 0 ∧
    (a = r i ∨ a = r j ∨ minor (M (r i)) (M a) i j ≠ 0)

private theorem partner_diff {M : R → C → K} {r : C → R} {u : C → K}
    (hr : Leaders M r) {i j : C} (hd : r i ≠ r j)
    (hu : u i ≠ 0 ∨ u j ≠ 0) : Partner M r u i j := by
  rcases one_partner (hr.indep i j hd) hu with hi | hj
  · exact ⟨r i, hi, Or.inl rfl⟩
  · exact ⟨r j, hj, Or.inr (Or.inl rfl)⟩

/-- Single descent, including the constant-ratio and constant-leader cases. -/
theorem partner_split {M : R → C → K} {r : C → R} {u : C → K}
    (hr : Leaders M r) (htwo : TwoRows M) (hu : ∃ i, u i ≠ 0) :
    Splits (Partner M r u) := by
  let η := fun i => u i / M (r i) i
  obtain ⟨p, hp⟩ := hu
  by_cases hη : ∃ i j, η i ≠ η j
  · refine Splits.of_labels η hη ?_
    intro i j hij
    by_cases hd : r i = r j
    · refine ⟨r i, ?_, Or.inl rfl⟩
      have hx := hr.hit j
      rw [← hd] at hx
      apply (ratios_differ (hr.hit i) hx).mp
      simpa only [η, hd] using hij
    · apply partner_diff hr hd
      by_cases h : u i = 0
      · right
        intro h'
        apply hij
        simp [η, h, h']
      · exact Or.inl h
  have heq : ∀ i j, η i = η j := fun i j => by
    by_contra h
    exact hη ⟨i, j, h⟩
  have hscale : ∀ i, u i = η p * M (r i) i :=
    fun i => (div_eq_iff (hr.hit i)).mp (heq i p)
  have hn : η p ≠ 0 := div_ne_zero hp (hr.hit p)
  by_cases hv : ∃ i j, r i ≠ r j
  · refine Splits.of_labels r hv ?_
    intro i j hij
    apply partner_diff hr hij
    left
    rw [hscale i]
    exact mul_ne_zero hn (hr.hit i)
  have hc : ∀ i, r i = r p := fun i => by
    by_contra h
    exact hv ⟨i, p, h⟩
  obtain ⟨a, b, i, j, hab⟩ := htwo
  have hrow : ∀ w, M (r p) w ≠ 0 := fun w => by rw [← hc w]; exact hr.hit w
  have hg : ∃ g, minor (M (r p)) (M g) i j ≠ 0 := by
    rcases one_partner hab (u := M (r p)) (Or.inl (hrow i)) with h | h
    · exact ⟨a, h⟩
    · exact ⟨b, h⟩
  obtain ⟨g, h⟩ := hg
  have h' : minor (M g) (M (r p)) i j ≠ 0 := by
    rw [minor_swap]
    exact neg_ne_zero.mpr h
  refine (inactive_mismatch hrow ⟨i, j, h'⟩).mono ?_
  intro v w hgw
  have hg' : minor (M (r p)) (M g) v w ≠ 0 := by
    rw [minor_swap]
    exact neg_ne_zero.mpr hgw
  refine ⟨g, ?_, Or.inr (Or.inr (by rw [hc v]; exact hg'))⟩
  have hm : minor u (M g) v w = η p * minor (M (r p)) (M g) v w := by
    unfold minor
    rw [hscale v, hscale w, hc v, hc w]
    ring
  rw [hm]
  exact mul_ne_zero hn hg'

theorem inactive_hub {M : R → C → K} {r : C → R} {u : C → K}
    (hr : Leaders M r) (htwo : TwoRows M) (hu : ∃ i, u i ≠ 0) :
    Splits (fun i j => ∃ a, minor u (M a) i j ≠ 0) := by
  apply (partner_split hr htwo hu).mono
  rintro i j ⟨a, h, _⟩
  exact ⟨a, h⟩

/-- Different labels at the lower level can be witnessed using just one
crossing inquiry at the higher level. -/
theorem active_hub {M : R → C → K} {r : C → R} (label : R → B)
    (hr : Leaders M r) (htwo : TwoRows M)
    (mixed : ∃ a b i j, M a i ≠ 0 ∧ M b j ≠ 0 ∧ label a ≠ label b) :
    Splits (fun i j => ∃ a b, label a ≠ label b ∧ minor (M a) (M b) i j ≠ 0) := by
  by_cases varying : ∃ i j, label (r i) ≠ label (r j)
  · refine Splits.of_labels (fun i => label (r i)) varying ?_
    intro i j h
    exact ⟨r i, r j, h, hr.indep i j (fun he => h (congrArg label he))⟩
  obtain ⟨a, b, i, j, ha, hb, hab⟩ := mixed
  have hconst : ∀ v, label (r v) = label (r i) := fun v => by
    by_contra h
    exact varying ⟨v, i, h⟩
  have hu : ∃ u, (∃ v, M u v ≠ 0) ∧ ∀ v, label u ≠ label (r v) := by
    by_cases h : label a = label (r i)
    · refine ⟨b, ⟨j, hb⟩, ?_⟩
      intro v he
      exact hab (h.trans (he.trans (hconst v)).symm)
    · refine ⟨a, ⟨i, ha⟩, ?_⟩
      intro v he
      exact h (he.trans (hconst v))
  obtain ⟨u, hu, hd⟩ := hu
  apply (partner_split hr htwo hu).mono
  rintro v w ⟨g, hg, hcase⟩
  by_cases h : label u = label g
  · rcases hcase with he | he | hminor
    · exact (hd v (h.trans (congrArg label he))).elim
    · exact (hd w (h.trans (congrArg label he))).elim
    · exact ⟨r v, g, fun he => hd v (h.trans he.symm), hminor⟩
  · exact ⟨u, g, h, hg⟩

end UMP.Restore
