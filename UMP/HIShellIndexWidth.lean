import UMP.HIShellIndex
import UMP.ShellChainWidthBud

/-!
# Bounding the actual populated table

The independent vectors in this calculation are evaluations of the
supports read from the actual lists. The number of options includes the
single dummy whenever the corresponding list is empty.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Shell Shell.ChainWidth Sum
variable {I W F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    [Field F] {x : I → Selection n → W → F} {tip : I → ℕ}

def paid (tip : I → ℕ) (p : Index L m) := offset p % 2 = tip p.1

instance (p : Index L m) : Decidable (paid tip p) := by unfold paid; infer_instance

abbrev Paid (L : I → ℕ) (m : Menu I n) (tip : I → ℕ) :=
  {p : Index L m // paid tip p}

/-- Per-side data of a block. The terminal equality is the count of a
single nonzero cofactor term. If the height is zero, take terminal = ∅
and exitBit = tip. Independence is only needed at the charged levels. -/
structure Side (x : Selection n → W → F) (m : ℕ → List (Selection n))
    (U : Selection n) (L tip : ℕ) where
  terminal : Selection n
  height : terminal.card = L
  exitBit : ℕ
  bt : tip ≤ 1
  bu : exitBit ≤ 1
  term : 2 * (terminal ∩ U).card + tip = L + exitBit
  buds : Buds U
  place : Raw U buds.n → ℕ
  coord : Raw U buds.n → W
  independent : ∀ j ∈ stages tip L,
    LinearIndependent F (fun k : Fin (m (j+1)).length => x ((m (j+1)).get k))
  cover : ∀ j ∈ stages tip L, ∀ R ∈ m (j+1), ∀ z, x R z ≠ 0 →
    ∃ a : ↥(layer place j), coord a.val = z

theorem side_bound {y : Selection n → W → F} {l : ℕ → List (Selection n)}
    {U : Selection n} {h t : ℕ} (a : Side y l U h t) :
    (stages t h).card ≤ U.card ∧
    (∑ j ∈ stages t h, max 1 (l (j+1)).length) ≤ 5 * U.card := by
  have count := a.term
  have step : (stages t h).card ≤ U.card := by
    rw [stages_count _ _ a.bt]
    have := card_le_card (inter_subset_right : (a.terminal ∩ U) ⊆ U)
    have := a.bt
    have := a.bu
    omega
  have cap := disjoint_entries univ (stages t h) (layer a.place)
    (fun _ _ => subset_univ _) (by
      intro i _ j _ p pi pj
      exact (mem_filter.mp pi).2.symm.trans (mem_filter.mp pj).2)
  rw [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,Fintype.card_fin] at cap
  have size : (∑ j ∈ stages t h, max 1 (l (j+1)).length) ≤
      (stages t h).card + ∑ j ∈ stages t h, (layer a.place j).card := by
    have e : (∑ _j ∈ stages t h, 1) = (stages t h).card := by simp
    rw [← e,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have li := restrict_basis (a.independent j hj) (fun p : ↥(layer a.place j) => a.coord p.val)
      (fun k z nz => a.cover _ hj _ (List.get_mem _ k) z nz)
    have lim := li.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at lim
    omega
  have := a.buds.bound
  exact ⟨step,by omega⟩

variable [Fintype I]

theorem paid_card (L : I → ℕ) (m : Menu I n) (tip : I → ℕ) :
    Fintype.card (Paid L m tip) =
      ∑ i, ∑ j ∈ stages (tip i) (L i), max 1 (m i (j+1)).length := by
  rw [Fintype.card_subtype,card_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma,stages,sum_filter,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  by_cases e : j.val % 2 = tip i
  · simp [paid,offset,e,entries_length]
  · simp [paid,offset,e]

variable [DecidableEq I] {g : Fin n → I}

theorem paid_bound {T : Selection n}
    (P : ∀ i, Side (x i) (m i) (part g T i) (L i) (tip i)) :
    (∑ i, (stages (tip i) (L i)).card) ≤ T.card ∧
    Fintype.card (Paid L m tip) ≤ 5 * T.card := by
  rw [paid_card,← volume g T,mul_sum]
  exact ⟨sum_le_sum (fun i _ => (side_bound (P i)).1),
    sum_le_sum (fun i _ => (side_bound (P i)).2)⟩

/-- Basic rows include both endpoints of the selected-side records and
all singleton coordinates. Columns are all nonbasic endpoints. -/
abbrev Row (L : I → ℕ) (m : Menu I n) (tip : I → ℕ) (r : ℕ) :=
  Shell.Chain.V (Paid L m tip) (Fin r)

abbrev Col (L : I → ℕ) (m : Menu I n) (tip : I → ℕ) :=
  Paid L m (fun i => 1 - tip i) ⊕ Paid L m (fun i => 1 - tip i)

theorem area {A : PairMatrix F r n} {s : Selection n} (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i)) :
    (∑ i, L i) ≤ n ∧ Fintype.card (Row L m tip r) ≤ 6*r ∧
    Fintype.card (Col L m tip) ≤ 5*(2*n) ∧
    Fintype.card (Row L m tip r × Col L m tip) ≤ 30*(2*n)*r := by
  obtain ⟨a,b⟩ := paid_bound P
  obtain ⟨c,d⟩ := paid_bound Q
  rw [card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin] at c d
  have bound := ind.bound
  have split : (∑ i, L i) =
      (∑ i, (stages (tip i) (L i)).card) + ∑ i, (stages (1-tip i) (L i)).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [stages_count _ _ (P i).bt,stages_count _ _ (Q i).bt]
    have := (P i).bt
    omega
  have lim : s.card ≤ n := by simpa using card_le_univ s
  have row : Fintype.card (Row L m tip r) ≤ 6*r := by
    simp only [Row,Shell.Chain.V,Fintype.card_sum,Fintype.card_fin]
    omega
  have col : Fintype.card (Col L m tip) ≤ 5*(2*n) := by
    rw [Fintype.card_sum]
    omega
  refine ⟨by omega,row,col,?_⟩
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul row col).trans (by ring_nf; exact le_rfl)

end UMP.HI.Face.Stair.Layout
