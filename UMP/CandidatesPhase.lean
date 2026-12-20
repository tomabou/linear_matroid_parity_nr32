import UMP.Candidates
import UMP.Metric

/-!
# Reuse of one layer during a shortest-distance phase

The phase law allows the enumerator to discard every touched label in
advance. At the k-th step exactly k*a original labels have been deleted
and k*(a+1) previously unselected labels have been inserted.
-/
namespace UMP.Candidates

open scoped symmDiff

variable {F : Type} [Field F] {n r k a : ℕ}
variable {A : PairMatrix F r n} {u s t : Selection n}

/-- Independent outputs in this restricted layer are exactly the remaining
gain-one moves at the current phase distance. -/
theorem phase_iff (ha : Comparison A) (h : Phase A u s k (2*a+1)) :
    t ∈ restricted (u ∆ s) s a ∧ Independent A t ↔
      Gain A s t ∧ distance s t = 2*a+1 := by
  constructor
  · rintro ⟨ht,hi⟩
    obtain ⟨hc,hd,_⟩ := mem_restricted.mp ht
    exact ⟨⟨hi,hc⟩,hd⟩
  · rintro ⟨hg,hd⟩
    exact ⟨mem_restricted.mpr ⟨hg.2,hd,(h.append ha hg hd).1⟩,hg.1⟩

theorem phase_accept (ha : Comparison A) (h : Phase A u s k (2*a+1))
    (ht : t ∈ restricted (u ∆ s) s a) (hi : Independent A t) :
    Phase A u t (k+1) (2*a+1) ∧ Shortest A s t := by
  obtain ⟨hg,hd⟩ := (phase_iff ha h).mp ⟨ht,hi⟩
  exact (h.append ha hg hd).2

/-- If every restricted candidate failed the linear independence test,
there is no gain left in this phase or any earlier layer. -/
theorem phase_closed (ha : Comparison A) (h : Phase A u s k (2*a+1))
    (failed : ∀ t ∈ restricted (u ∆ s) s a, ¬ Independent A t)
    (hg : Gain A s t) : 2*a+1 < distance s t := by
  apply h.strictly_later ha _ hg
  intro v hv hd
  exact failed v ((phase_iff ha h).mpr ⟨hv,hd⟩).1 hv.1

theorem phase_count (h : Phase A u s k (2*a+1)) :
    (restricted (u ∆ s) s a).length =
      (u.card - k*a).choose a * (n - (u.card + k*(a+1))).choose (a+1) := by
  have hd := h.exactDist
  rw [distance,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm k 2,
    Nat.mul_assoc] at hd
  have hl := Finset.card_sdiff_add_card_inter u s
  have hr := Finset.card_sdiff_add_card_inter s u
  rw [Finset.inter_comm s u] at hr
  have hc := h.count
  have hcup := Finset.card_union_add_card_inter u s
  have hi : (u ∩ s).card = u.card - k*a := by omega
  have hu : (u ∪ s).card = u.card + k*(a+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [length_phase,hi,hu]

end UMP.Candidates
