import UMP.Problem
import UMP.ShellArea

/-!
# Width of the static root chains, counted separately on either side

A tip, an exit or a pair is counted on the side currently under study.
A bud that can occur as a terminal coordinate pays for itself by a
strict inclusion of sets of *real* pairs on that side. Thus the estimate
does not need a count of all auxiliary positions ever allocated.
-/
namespace UMP.Shell.ChainWidth

open Finset

variable {E : Type} [DecidableEq E]

/-- Nonempty laminar subfamilies, including singleton blocks. -/
theorem packing (U : Finset E) (A : Finset (Finset E)) (u : U.Nonempty)
    (sub : ∀ c ∈ A, c ⊆ U) (pos : ∀ c ∈ A, c.Nonempty)
    (lam : ∀ c ∈ A, ∀ d ∈ A, c ⊆ d ∨ d ⊆ c ∨ Disjoint c d) :
    A.card + 1 ≤ 2 * U.card := by
  have up := card_pos.mpr u
  let R := A.erase U
  have rest : A.card ≤ R.card + 1 := by
    unfold R
    by_cases h : U ∈ A
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega
  by_cases h : R.Nonempty
  · obtain ⟨C,hc,top⟩ := R.exists_max_image Finset.card h
    have ca : C ∈ A := (mem_erase.mp hc).2
    have cp := pos C ca
    have cs := sub C ca
    have small : C.card < U.card :=
      card_lt_card ⟨cs, fun w => (mem_erase.mp hc).1 (Subset.antisymm cs w)⟩
    have sz := card_sdiff_of_subset cs
    have cp' := card_pos.mpr cp
    let L := R.filter (fun d => d ⊆ C)
    let T := R.filter (fun d => ¬ d ⊆ C)
    have la : L ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
    have ta : T ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
    have ts : ∀ d ∈ T, d ⊆ U \ C := by
      intro d hd
      obtain ⟨dr,dc⟩ := mem_filter.mp hd
      rcases (lam d (ta hd) C ca).resolve_left dc with cd|sep
      · exact False.elim (dc (eq_of_subset_of_card_le cd (top d dr) ▸ Subset.rfl))
      · intro e he
        exact mem_sdiff.mpr ⟨sub d (ta hd) he,disjoint_left.mp sep he⟩
    have left := packing C L cp (fun _ x => (mem_filter.mp x).2)
      (fun d hd => pos d (la hd)) (fun d hd e he => lam d (la hd) e (la he))
    have right := packing (U \ C) T (card_pos.mp (by omega)) ts
      (fun d hd => pos d (ta hd)) (fun d hd e he => lam d (ta hd) e (ta he))
    have split : L.card + T.card = R.card := card_filter_add_card_filter_not (fun d => d ⊆ C)
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty] at rest
    omega
termination_by U.card
decreasing_by all_goals omega

/-- A local matching witnessing a terminal bud. Here the child tip is on
the opposite side and the parent exit on the counted side. The maps from
the tree to the pair sets are represented by C (child), P (parent). -/
structure Terminal (C P : Finset E) where
  q : ℕ
  p : ℕ
  d : ℕ
  D : ℕ
  chosen : Finset E
  otherChild : ℕ
  otherParent : ℕ
  exits : ℕ
  tip : ℕ
  exits_bit : exits ≤ 1
  tip_bit : tip ≤ 1
  active : 0 < (chosen ∩ C).card + otherChild
  child : (chosen ∩ C).card = otherChild + exits
  parent : (chosen ∩ P).card + tip = otherParent + 1
  gate : p ≤ q
  gap : d + 2 ≤ D
  roof : q + ((chosen ∩ C).card + otherChild) + q ≤ d
  atBud : p + ((chosen ∩ P).card + otherParent) + q = D

theorem Terminal.strict {C P : Finset E} (a : Terminal C P) (inside : C ⊆ P) :
    C.Nonempty ∧ C ⊂ P := by
  have h₁ := a.active
  have h₂ := a.child
  have h₃ := a.parent
  have h₄ := a.tip_bit
  have h₅ := a.exits_bit
  have h₆ := a.gate
  have h₇ := a.gap
  have h₈ := a.roof
  have h₉ := a.atBud
  have h₀ : (a.chosen ∩ C).card ≤ C.card := card_le_card inter_subset_right
  refine ⟨card_pos.mp (by omega),inside,?_⟩
  intro back
  have : (a.chosen ∩ P).card ≤ (a.chosen ∩ C).card :=
    card_le_card (inter_subset_inter Subset.rfl back)
  omega

/-- One potential bud coordinate for each bounding child. The separation
condition is just the relative location of two distinct parent edges in
the laminar tree, expressed after intersection with the counted side. -/
structure Buds (U : Finset E) where
  n : ℕ
  child : Fin n → Finset E
  parent : Fin n → Finset E
  sub : ∀ i, child i ⊆ parent i
  placed : ∀ i, parent i ⊆ U
  position : ∀ i j, i ≠ j →
    parent i ⊆ child j ∨ parent j ⊆ child i ∨ Disjoint (child i) (child j)
  witness : ∀ i, Terminal (child i) (parent i)

theorem Buds.bound {U : Finset E} (a : Buds U) : a.n ≤ 2 * U.card := by
  have edge := fun i => (a.witness i).strict (a.sub i)
  have inj : Function.Injective a.child := by
    intro i j e
    by_contra ne
    rcases a.position i j ne with s|s|s
    · exact (edge i).2.2 (e.symm ▸ s)
    · exact (edge j).2.2 (e ▸ s)
    · obtain ⟨x,hx⟩ := (edge i).1
      exact disjoint_left.mp s hx (e ▸ hx)
  by_cases hn : 0 < a.n
  · let A := univ.image a.child
    have lam : ∀ c ∈ A, ∀ d ∈ A, c ⊆ d ∨ d ⊆ c ∨ Disjoint c d := by
      rintro c hc d hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hd
      by_cases eq : i = j
      · exact .inl (eq ▸ Subset.rfl)
      rcases a.position i j eq with s|s|s
      · exact .inl ((a.sub i).trans s)
      · exact .inr (.inl ((a.sub j).trans s))
      · exact .inr (.inr s)
    have inside : ∀ i, a.child i ⊆ U := fun i => (a.sub i).trans (a.placed i)
    let i : Fin a.n := ⟨0,hn⟩
    have h := packing U A ((edge i).1.mono (inside i)) (by
      intro c hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact inside j) (by
      intro c hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact (edge j).1) lam
    have eq : A.card = a.n := by simp [A,card_image_of_injective _ inj]
    omega
  · omega

/-- The first step is opposite the initial tip. Index i denotes offset i+1. -/
def stages (tip L : ℕ) : Finset ℕ := (range L).filter fun i => i % 2 = tip

theorem stages_count (t L : ℕ) (bit : t ≤ 1) :
    (stages t L).card = (L + 1 - t) / 2 := by
  induction L with
  | zero => simp [stages]; omega
  | succ n ih =>
    unfold stages at *
    rw [range_add_one,filter_insert]
    by_cases h : n % 2 = t
    · rw [ite_eq_left h,card_insert_of_notMem,ih]
      · omega
      · simp
    · rw [ite_eq_right h,ih]
      omega

/-- The terminal balance determines both the charge for the entire prefix
and which side contains its last position. No intermediate witness needed. -/
theorem balance {t u a b : ℕ} (bt : t ≤ 1) (bu : u ≤ 1)
    (total : a + t = b + u) :
    (stages t (a+b)).card = a ∧ u = (t + a + b) % 2 := by
  rw [stages_count _ _ bt]
  omega

/-- The two formal ends have identical side for odd d and contact the
previous outlet at complementary grades. -/
theorem grade {s k : ℕ} (lo : 0 < s) (hi : s ≤ 2*k+1) :
    (2*k+2-s) + s = 2*k+2 ∧ (2*k+2-s) + (s-1) = 2*k+1 ∧
    (2*k+2-s) % 2 = s % 2 := by omega

variable {F : Type} [Field F]

/-- Raw slots consist of real endpoints and potential terminal buds.
A direction at offset i+1 uses just the raw slots of that grade. -/
abbrev Raw (U : Finset E) (buds : ℕ) := (↥U × Bool) ⊕ Fin buds

def layer {U : Finset E} {buds : ℕ} (g : Raw U buds → ℕ) (i : ℕ) :=
  univ.filter fun x => g x = i

/-- One side of a chain. The chosen support is a witness at the final
offset, or empty for length zero. The length is never rounded up to a
deadline. The vector dimensions may be zero at intermediate stages. -/
structure Packet (F : Type) [Field F] (U : Finset E) where
  B : Buds U
  offset : Raw U B.n → ℕ
  tip : ℕ
  exitSide : ℕ
  bt : tip ≤ 1
  bu : exitSide ≤ 1
  selected : Finset E
  inSide : selected ⊆ U
  outsideSide : ℕ
  matchCount : selected.card + tip = outsideSide + exitSide
  dim : ℕ → ℕ
  vectors : ∀ i, Fin (dim i) → ↥(layer offset i) → F
  independent : ∀ i, LinearIndependent F (vectors i)

namespace Packet
variable {U : Finset E} (a : Packet F U)

def length := a.selected.card + a.outsideSide
def paid := stages a.tip a.length
def choices := ∑ i ∈ a.paid, max 1 (a.dim i)

theorem steps : a.paid.card = a.selected.card := (balance a.bt a.bu a.matchCount).1

/-- A basis direction takes a distinct dimension of a *fixed* grade space.
Even counting two endpoint copies per choice, this is linear in the
number of original pairs on the specified side. -/
theorem width : a.paid.card ≤ U.card ∧ a.choices ≤ 5 * U.card := by
  have step : a.paid.card ≤ U.card := a.steps.trans_le (card_le_card a.inSide)
  have cap := disjoint_entries univ a.paid (layer a.offset)
    (fun _ _ => subset_univ _) (by
      intro i _ j _ x xi xj
      exact (mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2)
  rw [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    Fintype.card_fin] at cap
  have sparks : a.choices ≤ a.paid.card + ∑ i ∈ a.paid, (layer a.offset i).card := by
    have eq : (∑ _i ∈ a.paid, 1) = a.paid.card := by simp
    rw [← eq,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have lim := (a.independent i).fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at lim
    omega
  have budget := a.B.bound
  exact ⟨step,by omega⟩

end Packet

variable {I : Type} (J : Finset I) (U : I → Finset E) (P : ∀ i, Packet F (U i))

def stepCount := ∑ i ∈ J, (P i).paid.card
def choiceCount := ∑ i ∈ J, (P i).choices

/-- Each pair on the selected side belongs to at most one root shell. -/
theorem side_width (T : Finset E) (sub : ∀ i ∈ J, U i ⊆ T)
    (sep : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ U i, x ∈ U j → i = j) :
    stepCount J U P ≤ T.card ∧ choiceCount J U P ≤ 5 * T.card := by
  have bound := disjoint_entries T J U sub sep
  exact ⟨(sum_le_sum (fun i _ => (P i).width.1)).trans bound,
    (sum_le_sum (fun i _ => (P i).width.2)).trans (by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ bound)⟩

/-- With the input selection determining the basic side, even duplicating
the entrance for each option costs at most 5r endpoint slots. -/
theorem basic {r n : ℕ} {A : PairMatrix F r n} {s : UMP.Selection n}
    (V : I → UMP.Selection n) (Q : ∀ i, Packet F (V i)) (ind : Independent A s)
    (sub : ∀ i ∈ J, V i ⊆ s)
    (sep : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ V i, x ∈ V j → i = j) :
    2 * stepCount J V Q ≤ r ∧ 2 * choiceCount J V Q ≤ 5 * r := by
  obtain ⟨steps,opts⟩ := side_width J V Q s sub sep
  have bound := ind.bound
  constructor <;> omega

end UMP.Shell.ChainWidth
