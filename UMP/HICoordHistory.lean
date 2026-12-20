import UMP.HICoordSchedule
import UMP.HIShellTrace

/-!
# Phase boundaries with actual labels and no fresh basis sweep

The static determinant hypothesis is invariant under the normalization.
For any prefix the numbers of replacement rows and columns of the panel
are exact, even if the individual trial witnesses changed representatives.
-/

namespace UMP.Dictionary.Coord
open Augment

variable {F : Type} [Field F] {r n : ℕ}
  {s t : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}

theorem pivot (h : Completed A s Z) (g : Completed (normal h) s Z)
    (t : Selection n) (W : Finset (Fin r)) :
    PivotOK g t W ↔ PivotOK h t W := by
  rw [pivot_iff,pivot_iff]
  exact and_congr_right fun hw => completed h t hw

theorem segment (h : Completed A s Z) (t : Selection n) (a : ℕ)
    (z : List (Selection n) × Selection n) :
    Layers.Segment (normal h) t a z ↔ Layers.Segment A t a z := by
  constructor
  · intro seg
    exact ⟨(ready h _ _).mp seg.ready,seg.count,fun r =>
      (route h _ _ _).mp (seg.join ((route h _ _ _).mpr r))⟩
  · intro seg
    exact ⟨(ready h _ _).mpr seg.ready,seg.count,fun r =>
      (route h _ _ _).mpr (seg.join ((route h _ _ _).mp r))⟩

end UMP.Dictionary.Coord

namespace UMP.HI.Face.Stair
open Finset Dictionary Augment Layers Reverse
variable {n r a k : ℕ} {I E F : Type} [DecidableEq I] [Fintype I]
    [Field F] {A : PairMatrix F r n}
    {s t : Selection n} {Z W : Finset (Fin r)} {b : Completed A s Z}
    {B : Table I E F r} {g : Fin n → I} {m : Menu I n} {x : I → Selection n → E}
    {w : Tape I n}

/-- Includes all cardinalities and singular tests in the original statement. -/
theorem contracts_normal (b : Completed A s Z) (h : Completed (Coord.normal b) s Z) :
    Contracts B g x h a ↔ Contracts B g x b a := by
  simp only [Contracts,Reads,Coord.pivot b h]

/-- Exact width of the one panel from the phase start to this endpoint. -/
theorem History.panel (run : History B g m x Z a s k t W w)
    (rd : Ready A a s) (c : Contracts B g x b a) :
    W ⊆ Z ∧ Completed A t W ∧
    (Panels.Exec.rows s t Z W).length = k*(2*a+2) ∧
    (Panels.Exec.cols s t).length = k*(2*a+2) ∧ k*(2*a+2) ≤ r := by
  obtain ⟨num,d,p⟩ := published g rd (run.sound rd c).1
  obtain ⟨hw,h⟩ := (pivot_iff b).mp p
  have len : 2*(t \ s).card = k*(2*a+2) ∧
      2*(s \ t).card + (Z \ W).card = k*(2*a+2) := by
    have := card_sdiff_add_card_inter s t
    have rev := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at rev
    have := b.2
    have := h.2
    have := card_le_card hw
    rw [card_sdiff_of_subset hw] at num ⊢
    unfold distance at d
    rw [show 2*a+2 = 2*a+1+1 from rfl,Nat.mul_succ]
    omega
  refine ⟨hw,h,?_,?_,?_⟩
  · rw [Panels.Exec.rows_length,removal_count,len.2]
  · simpa [Panels.Exec.cols,List.length_product,Nat.mul_comm] using len.1
  · rw [← len.1]
    have := card_le_card (show t \ s ⊆ t from sdiff_subset)
    have := h.2
    omega

variable [AddCommGroup E] [Module F E] [DecidableEq F]
    {T : Stored.Packed F s Z} {N : ℕ}

/-- A closed chain phase feeds the next *actual* numerical execution.
The route witness still refers to the original matrix. -/
theorem History.restart (run : History B g m x Z a s k t W w)
    (rd : Ready A a s) (c : Contracts B g x b a) (law : Law B) (sp : Spans g m x F)
    (fail : ¬∃ u Y v, Trial B g m x w Z a s t W u Y v)
    (table : Stored.unpack T = fundamental b) (bound : 2*n ≤ N) (q : ℕ) :
    ∃ (l : List (Selection n)) (h : Completed A t W),
      l.length = k ∧ Segment A s (a+1) (l,t) ∧
      (Panels.Exec.rows s t Z W).length = k*(2*a+2) ∧
      Stored.unpack (Stored.exchange t W T) = fundamental h ∧
      let z := resumeAt T t W N q
      z.2 ≤ 3*(2*n)*r ∧ Ensures (AtBasis h N q) (fun y j _ _ => AtBasis h N j y) z.1 := by
  obtain ⟨_,_,_,_,l,hl,seg,_⟩ := run.close rd c law sp fail
  obtain ⟨hw,h,rows,_⟩ := run.panel rd c
  exact ⟨l,h,hl,seg,rows,updated b table h hw,resumeAt_frozen b table h hw bound q⟩

end UMP.HI.Face.Stair
