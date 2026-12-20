import UMP.HITightFace

/-! # Rechoosing entire blocks in a phase -/

namespace UMP.HI.Face
open Finset Layers
open scoped symmDiff

variable {F : Type} [Field F] {r n a k : ℕ} {s t u v : Selection n}
    {A : PairMatrix F r n} {blocks : List (Selection n)}

/-- Singleton blocks for direct pairs. Growth permits arbitrary replacement. -/
def refresh (blocks : List (Selection n)) (p q : Selection n) : Bool :=
  blocks.all fun b => decide ((p ∩ b) = (q ∩ b) ∨ (p ∩ b).card < (q ∩ b).card)

theorem refresh_of_subset {p q : Selection n} (inc : p ⊆ q) :
    refresh blocks p q = true := by
  rw [refresh,List.all_eq_true]
  intro b _
  apply decide_eq_true
  have sub : p ∩ b ⊆ q ∩ b := inter_subset_inter inc Subset.rfl
  exact (card_le_card sub).eq_or_lt.imp_left fun eq => eq_of_subset_of_card_le sub eq.ge

/-- The distance between the two consecutive endpoints can exceed d. -/
def Move (A : PairMatrix F r n) (a : ℕ) (blocks : List (Selection n))
    (s t u : Selection n) : Prop :=
  Tight A a s u ∧ u.card = t.card+1 ∧ refresh blocks (s ∆ t) (s ∆ u) = true

theorem move_of_gain (rd : Ready A a s) (h : Tight A a s t) (g : Gain A t u)
    (d : distance t u = 2*a+1) : Move A a blocks s t u := by
  obtain ⟨hu,inc⟩ := (h.residual rd).mp ⟨g.1,(weight_iff g.2).mpr (by simpa using d)⟩
  exact ⟨hu,g.2,refresh_of_subset inc⟩

theorem Tight.stop (h : Tight A a s t) (rd : Ready A a s)
    (fail : ¬∃ u, Move A a blocks s t u) : Ready A (a+1) t := by
  apply Bulk.advance_ready (h.ready rd)
  rintro ⟨v,g,d⟩
  exact fail ⟨v,move_of_gain rd h g d⟩

inductive Walk (A : PairMatrix F r n) (a : ℕ) (blocks : List (Selection n)) (s : Selection n) :
    ℕ → Selection n → Prop
  | start : Walk A a blocks s 0 s
  | step {k : ℕ} {t u : Selection n} : Walk A a blocks s k t → Move A a blocks s t u →
      Walk A a blocks s (k+1) u

theorem Walk.endpoint (w : Walk A a blocks s k t) (rd : Ready A a s) :
    Tight A a s t ∧ t.card = s.card + k := by
  induction w with
  | start => exact ⟨⟨rd.1,rfl⟩,rfl⟩
  | step _ m ih => exact ⟨m.1,by rw [m.2.1,ih.2,Nat.add_assoc]⟩

theorem Walk.volume (w : Walk A a blocks s k t) (rd : Ready A a s) :
    distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r := by
  obtain ⟨h,c⟩ := w.endpoint rd
  have d := (weight_iff c).mp h.2
  have := h.1.bound
  have := distance_overlap s t
  exact ⟨d,by omega⟩

theorem indexed {l : List (Selection n)} (h : Bulk.Chain A a s l t)
    (tail : List (Selection n)) (q : ℕ) :
    lengths s (l ++ tail) q =
      if tail.length < q ∧ q ≤ tail.length + l.length then 2*a+1 else lengths t tail q := by
  induction h with
  | nil => simp
  | @step s u l t _ _ len _ ih =>
    rw [List.cons_append,lengths,List.length_append,len,ih,List.length_cons]
    split_ifs <;> first | rfl | omega

/-- The shortest route witnessing the machine ledger can be chosen after the
last refresh. Its indices are exact even with an arbitrary continuation. -/
theorem Walk.splice (w : Walk A a blocks s k t) (rd : Ready A a s)
    (fail : ¬∃ u, Move A a blocks s t u) :
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  have h := w.endpoint rd
  obtain ⟨l,e,ch⟩ := (tight_iff_chain rd).mp h
  refine ⟨l,e,⟨h.1.stop rd fail,ch.segment.count,ch.segment.join⟩,?_⟩
  intro tail q
  rw [indexed ch,e]

end UMP.HI.Face
