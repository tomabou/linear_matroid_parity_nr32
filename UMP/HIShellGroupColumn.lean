import UMP.HIShellGroupCount
import UMP.HIReducedColumn
import UMP.HIShellIndexRect
import UMP.HIShellIndexForest

/-! # Local side equations of actual cofactor and direct columns -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

open Face.Stair

noncomputable def groupColumn (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N))) :
    ShellGroup s Z t j → UMP.Selection n → Node n r N ⊕ Node n r N → F
  | .inl i => localColumn s Z t j ps i.val
  | .inr e => fun _ => Pi.single (Named.tag (decide (e.val ∈ s)) (Sum.inl (e.val,true))) 1

theorem excess_inside {V : Type} [DecidableEq V] (U J : Finset V) (b : V → Bool) :
    Chart.excess b U J = ((Reduced.inside U J b true).card : ℤ) -
      ((Reduced.inside U J b false).card : ℤ) := by
  let f (x : V) := (if b x then (1 : ℤ) else 0) - (if b x = false then (1 : ℤ) else 0)
  have e : Chart.excess b U J = ∑ x ∈ U ∩ J, f x := by
    rw [show U ∩ J = U.filter (· ∈ J) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro x _
    cases hx : b x <;> by_cases m : x ∈ J <;> simp [f,Frozen.hit,hx,m]
  rw [e]
  unfold f
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [Reduced.inside]

theorem Source.local_bit (src : Source h t j ps) (i : ↥(maxima s Z t j))
    {P : UMP.Selection n} (sub : P ⊆ block (groupOf s Z t j) (.inl i))
    (nz : localColumn s Z t j ps i.val P ≠ 0) :
    2*(P ∩ s).card + tipBit s Z t j (.inl i) =
      P.card + (gate s Z t j (s ∆ P) i.val).b.toNat := by
  have b := localColumn_balance nz
  have e := src.local_excess i sub
  rw [excess_inside] at e
  dsimp only at b
  cases side : (gate s Z t j (s ∆ P) i.val).b <;>
    rw [side] at b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] at b ⊢ <;> omega

omit [Field F] in
theorem direct_unique (e : Stray s Z t j) {P : UMP.Selection n}
    (sub : P ⊆ block (groupOf s Z t j) (.inr e)) (pos : 0 < P.card) :
    P = {e.val} := by
  rw [group_singleton] at sub
  exact eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)

theorem Source.group_count (src : Source h t j ps) (i : ShellGroup s Z t j)
    (P : UMP.Selection n) (sub : P ⊆ block (groupOf s Z t j) i) (pos : 0 < P.card)
    (nz : groupColumn s Z t j ps i P ≠ 0) :
    ∃ u : ℕ, u ≤ 1 ∧ 2*(P ∩ s).card + tipBit s Z t j i = P.card + u := by
  rcases i with i|e
  · refine ⟨_,?_,src.local_bit i sub nz⟩
    cases (gate s Z t j (s ∆ P) i.val).b <;> decide
  · rw [direct_unique e sub pos]
    refine ⟨(decide (e.val ∈ s)).toNat,?_,?_⟩
    · cases decide (e.val ∈ s) <;> decide
    · by_cases m : e.val ∈ s
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr m)]
        simp [tipBit,m]
      · have e' : ({e.val} : UMP.Selection n) ∩ s = ∅ := by ext; simp; grind
        rw [e']
        simp [tipBit,m]

theorem Source.group_sides (src : Source h t j ps) :
    LocalSides (groupColumn s Z t j ps) (groupOf s Z t j) s
      (Face.Stair.Layout.exterior (r := r) (tipBit s Z t j)) :=
  Face.Stair.Layout.exterior_local tipBit_le src.group_count

open Face.Stair.Layout

theorem Source.group_area (src : Source h t j ps)
    {X : Type} {L : ShellGroup s Z t j → ℕ}
    {T : ∀ i, Fin (L i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n}
    (build : Built T (groupOf s Z t j) (groupColumn s Z t j ps))
    (last : ∀ i, 0 < L i → ∃ R, R ∈ generate T i (L i))
    (rows : ∀ i, Footprint T (Face.Stair.part (groupOf s Z t j) s i) (tipBit s Z t j i) i)
    (cols : ∀ i, Footprint T (Face.Stair.part (groupOf s Z t j) (univ \ s) i)
      (1-tipBit s Z t j i) i) :
    let m := generate T
    let tip := tipBit s Z t j
    (∑ i, L i) ≤ n ∧ Fintype.card (Row L m tip r) ≤ 6*r ∧
    Fintype.card (Col L m tip) ≤ 5*(2*n) ∧
    Fintype.card (Row L m tip r × Col L m tip) ≤ 30*(2*n)*r :=
  generate_area h.independent build tipBit_le last src.group_count rows cols

end UMP.HI.PhaseLink.Reduced
