import UMP.HIHorizonChain
import UMP.HIWaveObstruction

/-! # Two weights and the exact residual face of a shortest-distance phase -/

namespace UMP.HI.Face
open Finset Layers
open scoped symmDiff
variable {F : Type} [Field F] {r n a k : ℕ} {s t u : Selection n}
    {A : PairMatrix F r n}

def weight (a : ℕ) (s t : Selection n) : ℕ := a * t.card + (s ∩ t).card

def Tight (A : PairMatrix F r n) (a : ℕ) (s t : Selection n) : Prop :=
  Independent A t ∧ weight a s t = weight a s s

@[simp] theorem self (a : ℕ) (s : Selection n) : weight a s s = (a+1)*s.card := by
  simp [weight,add_mul]

theorem maximum (rd : Ready A a s) (ht : Independent A t) :
    weight a s t ≤ weight a s s := by
  rw [self]
  exact rd.approx ht

theorem Tight.card (h : Tight A a s t) : s.card ≤ t.card := by
  have e := h.2
  rw [self,weight,add_mul,one_mul] at e
  have c := card_le_card (show s ∩ t ⊆ t from inter_subset_right)
  by_contra! bad
  have := Nat.mul_le_mul_left a bad.le
  omega

theorem weight_iff (hc : t.card = s.card + k) :
    weight a s t = weight a s s ↔ distance s t = k*(2*a+1) := by
  rw [self,weight,hc,Nat.mul_add,Nat.add_mul,one_mul,
    Nat.mul_add k,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc,
    Nat.mul_comm k a]
  have := distance_overlap s t
  omega

theorem tight_iff_chain (rd : Ready A a s) :
    Tight A a s t ∧ t.card = s.card+k ↔
      ∃ l : List (Selection n), l.length = k ∧ Bulk.Chain A a s l t := by
  rw [Horizon.chain_iff rd]
  exact ⟨fun ⟨⟨ht,w⟩,c⟩ => ⟨ht,c,(weight_iff c).mp w⟩,
    fun ⟨ht,c,d⟩ => ⟨⟨ht,(weight_iff c).mpr d⟩,c⟩⟩

theorem Tight.ready (h : Tight A a s t) (rd : Ready A a s) : Ready A a t := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.card
  obtain ⟨_,_,ch⟩ := (tight_iff_chain rd).mp ⟨h,hk⟩
  exact ch.segment.ready

/-- Recentring an optimum costs exactly one per repeated change. -/
theorem Tight.loss (h : Tight A a s t) (u : Selection n) :
    weight a t t + weight a s u =
      weight a s s + weight a t u + ((s ∆ t) ∩ (t ∆ u)).card := by
  have e := h.2
  unfold weight at e ⊢
  simp only [inter_self] at e ⊢
  have := distance_overlap s u
  have := distance_overlap s t
  have := distance_overlap t u
  have := distance_triangle_exact s t u
  omega

theorem Tight.residual (h : Tight A a s t) (rd : Ready A a s) :
    Tight A a t u ↔ Tight A a s u ∧ s ∆ t ⊆ s ∆ u := by
  have lock : s ∆ t ⊆ s ∆ u ↔ ((s ∆ t) ∩ (t ∆ u)).card = 0 := by
    rw [card_eq_zero,← disjoint_iff_inter_eq_empty,disjoint_left]
    simp only [Finset.subset_iff,Finset.symmDiff_def,mem_union,mem_sdiff]
    constructor
    · intro e i x
      specialize e x
      tauto
    · intro e i x
      specialize e x
      tauto
  rw [lock]
  have := h.loss u
  constructor
  · rintro ⟨hu,eq⟩
    have := maximum rd hu
    exact ⟨⟨hu,by omega⟩,by omega⟩
  · rintro ⟨⟨hu,eq⟩,no⟩
    exact ⟨hu,by omega⟩

theorem Tight.terminal (h : Tight A a s t) (rd : Ready A a s) :
    Ready A (a+1) t ↔
      ∀ u, Tight A a s u → s ∆ t ⊆ s ∆ u → u.card ≤ t.card := by
  constructor
  · intro next u hu keep
    have ht := (h.residual rd).mpr ⟨hu,keep⟩
    have eq := ht.2
    have le := maximum next ht.1
    unfold weight at eq le
    rw [Nat.add_mul,Nat.add_mul] at le
    omega
  · intro last
    apply Bulk.advance_ready (h.ready rd)
    rintro ⟨v,g,d⟩
    obtain ⟨hv,sub⟩ := (h.residual rd).mp ⟨g.1,(weight_iff g.2).mpr (by simpa using d)⟩
    have := last v hv sub
    have := g.2
    omega

end UMP.HI.Face
