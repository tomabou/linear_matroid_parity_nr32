import UMP.Dictionary
import UMP.AugmentBases
import UMP.Run

/-!
# Shortest transitions in the current and cumulative dictionaries

Every shortest route on the input can be lifted to matching fundamental
minors. Both directions preserve the exact sequence of selected pairs.
The result is semantic and does not supply an efficient way to find a minor.
-/

namespace UMP.Dictionary

open Finset Augment

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
  {s t u : Selection n} {Z W U : Finset (Fin r)}

def Step (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) : Prop :=
  PivotOK h t W ∧ (Z \ W).card = 2

def First (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) : Prop :=
  Step h t W ∧ ∀ v Y, Step h v Y → distance s t ≤ distance s v

variable {h : Completed A s Z}

theorem Step.gain (a : Step h t W) : Gain A s t :=
  (sound h a.1 a.2).1

theorem Step.next (a : Step h t W) : Completed A t W :=
  ((pivot_iff h).mp a.1).2

theorem Step.rows (a : Step h t W) :
    (removed s t Z W).card = distance s t + 1 :=
  (sound h a.1 a.2).2

theorem nearest (g : Gain A s t) :
    ∃ v, Shortest A s v ∧ distance s v ≤ distance s t := by
  classical
  let B := univ.filter fun v => Gain A s v
  have ht : t ∈ B := mem_filter.mpr ⟨mem_univ t,g⟩
  obtain ⟨v,hv,hmin⟩ := B.exists_min_image (distance s) ⟨t,ht⟩
  exact ⟨v, ⟨(mem_filter.mp hv).2, fun u gu => hmin u (mem_filter.mpr ⟨mem_univ u,gu⟩)⟩,
    hmin t ht⟩

/-- Completeness for each *specified* shortest input transition. -/
theorem shortest_minor (h : Completed A s Z) (g : Shortest A s t) :
    ∃ W, First h t W := by
  obtain ⟨W,hw,ht,hc⟩ := shortest_completed h g
  exact ⟨W, ⟨(pivot_iff h).mpr ⟨hw,ht⟩,hc⟩, fun _ _ a => g.2 _ a.gain⟩

theorem First.shortest (f : First h t W) : Shortest A s t := by
  refine ⟨f.1.gain, fun v gv => ?_⟩
  obtain ⟨w,gw,le⟩ := nearest gv
  obtain ⟨Y,hy⟩ := shortest_minor h gw
  exact (f.2 w Y hy.1).trans le

theorem blocked_iff (h : Completed A s Z) (d : ℕ) :
    (∀ t W, Step h t W → d < distance s t) ↔
    (∀ t, Gain A s t → d < distance s t) := by
  constructor
  · intro hb t g
    obtain ⟨v,gv,le⟩ := nearest g
    obtain ⟨W,hw⟩ := shortest_minor h gv
    exact lt_of_lt_of_le (hb _ _ hw.1) le
  · exact fun hb t _ a => hb t a.gain

theorem no_step_iff (h : Completed A s Z) :
    (¬∃ t W, Step h t W) ↔ Optimal A s := by
  rw [optimal_iff_no_gain h.independent]
  constructor
  · rintro no ⟨t,g⟩
    obtain ⟨v,gv,_⟩ := nearest g
    obtain ⟨W,hw⟩ := shortest_minor h gv
    exact no ⟨v,W,hw.1⟩
  · rintro no ⟨t,W,ht⟩
    exact no ⟨t,ht.gain⟩

/-- Testing the *whole* exchange from the starting basis is exact after
any successful prefix, with no disjointness assumption on the real pairs. -/
theorem cumulative_iff (h : Completed A s Z) (ht : Completed A t W)
    (hw : W ⊆ Z) (hu : U ⊆ W) : PivotOK ht u U ↔ PivotOK h u U := by
  rw [pivot_iff ht, pivot_iff h, and_iff_right hu, and_iff_right (hu.trans hw)]

/-- A complete run specified only by successive determinant tests, their
minimum length among legal minors, and a final failed determinant search. -/
inductive Execution (A : PairMatrix F r n) :
    Selection n → Finset (Fin r) → List (Selection n) → Selection n → Finset (Fin r) → Prop
  | halt {s : Selection n} {Z : Finset (Fin r)} (h : Completed A s Z) (stop : ¬∃ t W, Step h t W) : Execution A s Z [] s Z
  | advance {s : Selection n} {Z : Finset (Fin r)} {t : Selection n} {W : Finset (Fin r)}
      {u : Selection n} {U : Finset (Fin r)} {l : List (Selection n)} (h : Completed A s Z) (step : First h t W)
      (rest : Execution A t W l u U) : Execution A s Z (t :: l) u U

variable {l : List (Selection n)}

theorem Execution.route (e : Execution A s Z l t W) : Route A s l t := by
  induction e with
  | halt h stop =>
    exact .halt h.independent ((optimal_iff_no_gain h.independent).mp ((no_step_iff h).mp stop))
  | advance h step _ ih => exact .advance h.independent step.shortest ih

theorem Execution.final_basis (e : Execution A s Z l t W) :
    W ⊆ Z ∧ Completed A t W ∧ (Z \ W).card = 2*l.length := by
  induction e with
  | halt h _ => exact ⟨le_rfl,h,by simp⟩
  | @advance s Z t W u U l h step _ ih =>
    have hw : W ⊆ Z := step.1.1.1
    obtain ⟨hu,hc,hn⟩ := ih
    have hs := step.1.2
    have a := Finset.card_le_card hw
    have b := Finset.card_le_card hu
    rw [card_sdiff_of_subset hw] at hs
    rw [card_sdiff_of_subset hu] at hn
    refine ⟨hu.trans hw,hc,?_⟩
    rw [card_sdiff_of_subset (hu.trans hw),List.length_cons]
    omega

theorem Execution.cumulative (e : Execution A s Z l t W) (h : Completed A s Z) :
    PivotOK h t W ∧ (Z \ W).card = 2*l.length :=
  ⟨(pivot_iff h).mpr ⟨e.final_basis.1,e.final_basis.2.1⟩, e.final_basis.2.2⟩

theorem lift_route (a : Route A s l t) (h : Completed A s Z) :
    ∃ W, Execution A s Z l t W := by
  induction a generalizing Z with
  | halt hi hn => exact ⟨_,.halt h ((no_step_iff h).mpr ((optimal_iff_no_gain hi).mpr hn))⟩
  | advance _ g _ ih =>
    obtain ⟨Y,hy⟩ := shortest_minor h g
    obtain ⟨U,hu⟩ := ih hy.1.next
    exact ⟨U,.advance h hy hu⟩

theorem route_iff (h : Completed A s Z) :
    Route A s l t ↔ ∃ W, Execution A s Z l t W :=
  ⟨fun a => lift_route a h, fun ⟨_,e⟩ => e.route⟩

theorem from_input (A : PairMatrix F r n) (l : List (Selection n)) (t : Selection n) :
    Route A ∅ l t ↔ ∃ W, Execution A ∅ univ l t W :=
  route_iff (initial A)

end UMP.Dictionary
