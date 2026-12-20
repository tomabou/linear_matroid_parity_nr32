import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Powerset

/-!
# Unweighted linear matroid parity

There are n input pairs and N = 2n columns. Relabeling the columns by
Fin n × Bool makes the pairing part of the type. We retain both copies of
a repeated column as separate labels, even when their vectors coincide.
-/

namespace UMP

abbrev PairMatrix (F : Type) (r n : ℕ) := Matrix (Fin r) (Fin n × Bool) F
abbrev Selection (n : ℕ) := Finset (Fin n)

variable {F : Type} {r n : ℕ}

def columns (A : PairMatrix F r n) (s : Selection n) : ↥s × Bool → (Fin r → F) :=
  fun p i => A i (p.1.val, p.2)

variable [Field F]

def Independent (A : PairMatrix F r n) (s : Selection n) : Prop :=
  LinearIndependent F (columns A s)

def Optimal (A : PairMatrix F r n) (s : Selection n) : Prop :=
  Independent A s ∧ ∀ t, Independent A t → t.card ≤ s.card

def Admissible (A : PairMatrix F r n) : Prop :=
  0 < r ∧ A.rank = r

variable {A : PairMatrix F r n} {s t : Selection n}

theorem independent_empty (A : PairMatrix F r n) : Independent A ∅ := by
  exact linearIndependent_empty_type

theorem Independent.subset (hs : Independent A s) (hts : t ⊆ s) : Independent A t := by
  let e : ↥t × Bool → ↥s × Bool := fun p => (⟨p.1.val, hts p.1.property⟩, p.2)
  have hi : Function.Injective e := by
    rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ he
    simpa [e] using he
  exact LinearIndependent.comp hs e hi

theorem Independent.bound (hs : Independent A s) : 2 * s.card ≤ r := by
  have h := LinearIndependent.fintype_card_le_finrank hs
  simpa [Module.finrank_pi, Nat.mul_comm] using h

theorem Independent.saturated (hs : Independent A s) (h : r < 2 * (s.card + 1)) :
    Optimal A s := by
  exact ⟨hs, fun t ht => by have := ht.bound; omega⟩

/-- Legal gain-one changes of the selected real pairs. -/
def Gain (A : PairMatrix F r n) (s t : Selection n) : Prop :=
  Independent A t ∧ t.card = s.card + 1

theorem optimal_iff_no_gain (hs : Independent A s) :
    Optimal A s ↔ ¬∃ t, Gain A s t := by
  constructor
  · rintro ho ⟨t, ht, hc⟩
    have := ho.2 t ht
    omega
  · refine fun h => ⟨hs, fun t ht => ?_⟩
    by_contra! hc
    obtain ⟨u, hu, he⟩ := Finset.exists_subset_card_eq (show s.card + 1 ≤ t.card from hc)
    exact h ⟨u, ht.subset hu, he⟩

/-- Number of pair labels that change membership. -/
def distance (s t : Selection n) : ℕ := (s \ t).card + (t \ s).card

theorem Gain.length (h : Gain A s t) : distance s t = 2 * (s \ t).card + 1 := by
  have a := Finset.card_sdiff_add_card_inter s t
  have b := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at b
  have := h.2
  unfold distance
  omega

theorem Gain.le_rank (hs : Independent A s) (h : Gain A s t) : distance s t + 1 ≤ r := by
  rw [h.length]
  have := h.1.bound
  have := h.2
  have := Finset.card_le_card (show s \ t ⊆ s from Finset.sdiff_subset)
  have := hs.bound
  omega

def Shortest (A : PairMatrix F r n) (s t : Selection n) : Prop :=
  Gain A s t ∧ ∀ u, Gain A s u → distance s t ≤ distance s u

end UMP
