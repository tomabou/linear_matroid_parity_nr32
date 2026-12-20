import UMP.ShellBandProbeCore

/-! # Physical rows and columns in the folded bands of a probe -/
namespace UMP.Shell.Chain.Probe
open Matrix Finset Sum

variable {F X U I : Type*} [Field F] [Fintype X] [Fintype I] [DecidableEq I]
    {h p f : ℕ} {g : U → ℕ} {M : Matrix U U F}

/-- Position counts, including the two singleton positions. This is a
combinatorial test, independent of all coefficients. -/
structure Shape (a : X → ℕ) (h p f : ℕ) : Prop where
  bound : ∀ x, a x ≤ 2*h+1
  width : ∀ b, b ≤ h → (atGrade a b).card =
    if p ≤ b ∧ b ≤ f then (if 2*h+1-f ≤ b then 2 else 1) else 0
  opp : ∀ b, b ≤ h → (atGrade a (2*h+1-b)).card = (atGrade a b).card

theorem Shape.covers {a : X → ℕ} (sh : Shape a h p f) (x : X) :
    ∃ b, p ≤ b ∧ b ≤ h ∧ b ≤ f ∧ (a x = b ∨ a x + b = 2*h+1) := by
  let b := min (a x) (2*h+1-a x)
  have := sh.bound x
  have bh : b ≤ h := by unfold b; omega
  have side : a x = b ∨ a x + b = 2*h+1 := by unfold b; omega
  have pos : 0 < (atGrade a b).card := by
    rcases side with e|e
    · exact card_pos.mpr ⟨x,mem_grade.mpr e⟩
    · rw [← sh.opp b bh]
      exact card_pos.mpr ⟨x,mem_grade.mpr (by omega)⟩
  rw [sh.width b bh] at pos
  exact ⟨b,by split_ifs at pos <;> omega, bh, by split_ifs at pos <;> omega,side⟩

private theorem count_eq {a : X → ℕ} {b : ℕ} :
    (atGrade a b).card = ∑ x, if a x = b then 1 else 0 := by
  simp [atGrade]

theorem shape (tight : Complementary (2*h+1) g M)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) :
    Shape (g ∘ Sum.elim i (Sum.elim j s)) h p f := by
  have card := (tight.band_count i j s pair ps qs ph cap nz).1
  have size := tight.band_length i j s pair ps qs cap nz
  let u := Sum.elim i (Sum.elim j s)
  let a := g ∘ u
  change (M.submatrix u u).det ≠ 0 at nz
  change Shape a h p f
  rw [Matrix.det_apply'] at nz
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  have edges (x) : a (σ x) + a x = 2*h+1 :=
    tight _ _ (prod_ne_zero_iff.mp (right_ne_zero_of_mul ne) x (mem_univ _))
  refine ⟨fun x => by have := edges x; omega,?_,?_⟩
  · intro b bh
    have records : (∑ x, ((if g (i x) = b then 1 else 0) + if g (j x) = b then 1 else 0)) =
        Fintype.card {x // min (g (i x)) (g (j x)) = b} := by
      rw [Fintype.card_subtype,← (show ∀ (s : Finset I), ∑ _ ∈ s, (1 : ℕ) = s.card from fun a => by simp),sum_filter]
      apply sum_congr rfl
      intro x _
      have := pair x
      split_ifs <;> omega
    rw [count_eq]
    simp only [a,u,Function.comp_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_bool,ps,qs]
    erw [← add_assoc,← sum_add_distrib,records,card b bh]
    split_ifs <;> omega
  · intro b bh
    rw [count_eq,count_eq,← Equiv.sum_comp σ (fun x => if a x = b then 1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    have := edges x
    split_ifs <;> omega

end UMP.Shell.Chain.Probe
