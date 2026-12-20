import UMP.FrozenDet

/-!
# Laminar deadlines and the static HI level calculation

The input to this file consists of the local facts of a stopped search. The
parent relation is defined by strict set inclusion, not by arbitrary pointers.
The actual construction of the search forest is separate from these results.
-/

namespace UMP.Frozen

open Finset

variable {V F : Type*} [DecidableEq V]

namespace Chart

variable (D : Chart V)

def Laminar : Prop := ∀ H ∈ D.cuts, ∀ K ∈ D.cuts, ∀ x ∈ H, x ∈ K → H ⊆ K ∨ K ⊆ H

def Top (H : Finset V) : Prop := ∀ K ∈ D.cuts, H ⊆ K → H = K

def Parent (H P : Finset V) : Prop :=
  H ⊂ P ∧ ∀ K ∈ D.cuts, H ⊂ K → P ⊆ K

def LCA (x y : V) (H : Finset V) : Prop :=
  H ∈ D.cuts ∧ x ∈ H ∧ y ∈ H ∧ ∀ K ∈ D.cuts, x ∈ K → y ∈ K → H ⊆ K

def nodeTime (H : Finset V) : ℤ :=
  D.d - 2 * ∑ K ∈ D.cuts, if H ⊆ K then D.weight K else 0

variable {D : Chart V} {H P : Finset V} {x y : V}

/-- Each nonempty cut has a genuine least proper containing cut, unless
its parent is the outer root. -/
theorem Laminar.top_or_parent (hl : D.Laminar) (hne : H.Nonempty) :
    D.Top H ∨ ∃ P ∈ D.cuts, D.Parent H P := by
  by_cases ht : D.Top H
  · exact Or.inl ht
  right
  let S := D.cuts.filter fun K => H ⊂ K
  have hS : S.Nonempty := by
    unfold Top at ht
    push Not at ht
    obtain ⟨K, hK, hs, hne'⟩ := ht
    exact ⟨K, mem_filter.mpr ⟨hK, Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne'⟩⟩⟩
  obtain ⟨P, hp, hmin⟩ := S.exists_min_image Finset.card hS
  obtain ⟨hP, hsub⟩ := mem_filter.mp hp
  refine ⟨P, hP, hsub, fun K hK h => ?_⟩
  obtain ⟨z, hz⟩ := hne
  rcases hl P hP K hK z (hsub.1 hz) (h.1 hz) with hpk | hkp
  · exact hpk
  · exact (eq_of_subset_of_card_le hkp (hmin K (mem_filter.mpr ⟨hK, h⟩))).symm.subset

omit [DecidableEq V] in
theorem parent_unique {Q : Finset V} (hP : P ∈ D.cuts) (hQ : Q ∈ D.cuts)
    (hp : D.Parent H P) (hq : D.Parent H Q) : P = Q :=
  Finset.Subset.antisymm (hp.2 Q hQ hq.1) (hq.2 P hP hp.1)

theorem Laminar.root_or_lca (hl : D.Laminar) (x y : V) :
    (∀ K ∈ D.cuts, ¬ (x ∈ K ∧ y ∈ K)) ∨ ∃ H, D.LCA x y H := by
  let S := D.cuts.filter fun K => x ∈ K ∧ y ∈ K
  by_cases h : S.Nonempty
  · obtain ⟨J, hj, hmin⟩ := S.exists_min_image Finset.card h
    obtain ⟨hJ, hx, hy⟩ := mem_filter.mp hj
    refine Or.inr ⟨J, hJ, hx, hy, fun K hK h₁ h₂ => ?_⟩
    rcases hl J hJ K hK x hx h₁ with hjk | hkj
    · exact hjk
    · exact (eq_of_subset_of_card_le hkj (hmin K (mem_filter.mpr ⟨hK, h₁, h₂⟩))).symm.subset
  · exact Or.inl fun K hK hxy => h ⟨K, mem_filter.mpr ⟨hK, hxy⟩⟩

theorem LCA.time (h : D.LCA x y H) : D.deadline x y = D.nodeTime H := by
  unfold deadline nodeTime
  have e : ∀ K ∈ D.cuts, (x ∈ K ∧ y ∈ K) ↔ H ⊆ K := by
    intro K hK
    exact ⟨fun a => h.2.2.2 K hK a.1 a.2, fun s => ⟨s h.2.1, s h.2.2.1⟩⟩
  congr 2
  exact sum_congr rfl fun K hK => by simp [inside, e K hK]

theorem root_deadline (h : ∀ K ∈ D.cuts, ¬ (x ∈ K ∧ y ∈ K)) :
    D.deadline x y = D.d := by
  unfold deadline
  rw [Finset.sum_eq_zero (fun K hK => by simp [inside, h K hK]), mul_zero, sub_zero]

theorem Top.time (ht : D.Top H) (hH : H ∈ D.cuts) :
    D.nodeTime H = D.d - 2 * D.weight H := by
  have a : (∑ K ∈ D.cuts, if H ⊆ K then D.weight K else 0) = D.weight H := by
    refine (Finset.sum_eq_single_of_mem H hH fun K hK hne => ?_).trans (by simp)
    exact ite_eq_right (fun s => hne (ht K hK s).symm)
  rw [nodeTime, a]

/-- Telescoping across an actual parent edge. -/
theorem Parent.time (hp : D.Parent H P) (hH : H ∈ D.cuts) :
    D.nodeTime H = D.nodeTime P - 2 * D.weight H := by
  have a : (∑ K ∈ D.cuts, if H ⊆ K then D.weight K else 0) =
      D.weight H + ∑ K ∈ D.cuts, if P ⊆ K then D.weight K else 0 := by
    have b : (∑ K ∈ D.cuts, if H = K then D.weight K else 0) = D.weight H := by
      rw [Finset.sum_ite_eq, ite_eq_left hH]
    rw [← b, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun K hK => ?_
    by_cases he : H = K
    · subst K
      simp [hp.1.2]
    have eq : H ⊆ K ↔ P ⊆ K :=
      ⟨fun s => hp.2 K hK (Finset.ssubset_iff_subset_ne.mpr ⟨s, he⟩),
       fun s => Finset.Subset.trans hp.1.1 s⟩
    simp [eq, he]
  unfold nodeTime
  rw [a]
  omega

/-- A weight computed from adjacent HI deadlines recovers every deadline
given by the search, even in the presence of zero gaps. -/
theorem Laminar.time_of_gaps (hl : D.Laminar) (time : Finset V → ℤ)
    (hne : ∀ H ∈ D.cuts, H.Nonempty)
    (ht : ∀ H ∈ D.cuts, D.Top H → time H = D.d - 2 * D.weight H)
    (hp : ∀ H ∈ D.cuts, ∀ P ∈ D.cuts, D.Parent H P →
      time H = time P - 2 * D.weight H) :
    ∀ H ∈ D.cuts, D.nodeTime H = time H := by
  intro J hJ
  by_contra bad
  let A := D.cuts.filter fun H => D.nodeTime H ≠ time H
  have ha : A.Nonempty := ⟨J, mem_filter.mpr ⟨hJ, bad⟩⟩
  obtain ⟨K, hk, hmax⟩ := A.exists_max_image Finset.card ha
  obtain ⟨hK, hbad⟩ := mem_filter.mp hk
  apply hbad
  rcases hl.top_or_parent (hne K hK) with ht' | ⟨Q, hQ, hp'⟩
  · rw [ht'.time hK, ht K hK ht']
  · have q : D.nodeTime Q = time Q := by
      by_contra notq
      exact (Finset.card_lt_card hp'.1).not_ge (hmax Q (mem_filter.mpr ⟨hQ, notq⟩))
    rw [hp'.time hK, hp K hK Q hQ hp', q]

/-- Numerical bound on the number of positive ancestors of any one slot. -/
theorem depth_bound (hw : ∀ H ∈ D.cuts, 0 < D.weight H) (x : V)
    (hd : 0 ≤ D.deadline x x) :
    2 * ((D.cuts.filter (fun H => x ∈ H)).card : ℤ) ≤ D.d := by
  let S := D.cuts.filter (fun H => x ∈ H)
  have b : (S.card : ℤ) ≤ ∑ H ∈ S, D.weight H := by
    have h := Finset.sum_le_sum (s := S) (f := fun _ => (1 : ℤ)) (g := D.weight)
      (fun H hH => Int.add_one_le_of_lt (hw H (mem_filter.mp hH).1))
    simpa using h
  have a : (∑ H ∈ D.cuts, D.weight H * inside H (x, x)) = ∑ H ∈ S, D.weight H := by
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun H _ => by simp [inside]
  rw [deadline, a] at hd
  change 2 * (S.card : ℤ) ≤ _
  omega

/-- A pair of vertices for which there is no positive-cost separating cut
can be contracted without changing the remaining deadlines. -/
def positivePart (D : Chart V) : Chart V :=
  { D with cuts := D.cuts.filter fun H => 0 < D.weight H }

theorem positivePart_deadline (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H) (x y : V) :
    D.positivePart.deadline x y = D.deadline x y := by
  unfold deadline positivePart
  simp only [Finset.sum_filter]
  congr 2
  refine sum_congr rfl fun K hK => ?_
  by_cases h : 0 < D.weight K
  · simp [h]
  · have z := le_antisymm (le_of_not_gt h) (hw K hK)
    simp [z]

theorem positivePart_feasible [Zero F] {A : V → V → F}
    (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H) (h : D.Feasible A) :
    D.positivePart.Feasible A := by
  intro u v hn
  change 0 ≤ D.level u + D.level v - D.positivePart.deadline u v
  rw [positivePart_deadline hw]
  exact h u v hn

end Chart

end UMP.Frozen
