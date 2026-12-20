import UMP.ShellChainMinorGrade

/-! # Folded bands at an anchor and a test singleton

For a wall of height D = 2h+1 the external grades are p and D-f.
The counts below concern record occurrences in an arbitrary nonsingular
test. They require neither a unique matching nor a prescribed path.
-/
namespace UMP.Shell.Chain
open Matrix Sum Finset

variable {F U I : Type*} [Field F] [Fintype I] [DecidableEq I]
    {h p f : ℕ} {g : U → ℕ} {M : Matrix U U F}

private def endsAt (g : U → ℕ) (i j : I → U) (n : ℕ) : ℕ :=
  ∑ a, ((if g (i a) = n then 1 else 0) + if g (j a) = n then 1 else 0)

private theorem increment (t n : ℕ) :
    (if t < n+1 then 1 else 0) =
      (if t < n then 1 else 0) + if t = n then 1 else 0 := by
  split_ifs <;> omega

/-- Across consecutive levels, an anchor enters at p+1, the test
singleton enters at D-f+1, and a path ending at f leaves at f+1.
The second endpoint of an option is counted separately here. -/
private theorem Complementary.ends (tight : Complementary (2*h+1) g M)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) (n : ℕ) (hn : n ≤ h+1) :
    endsAt g i j n + (if f < n then 1 else 0) =
      (if p < n then 1 else 0) + if 2*h+1-f < n then 1 else 0 := by
  let u := Sum.elim i (Sum.elim j s)
  change (M.submatrix u u).det ≠ 0 at nz
  rw [Matrix.det_apply'] at nz
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  have edge (a : V I Bool) : g (u (σ a)) + g (u a) = 2*h+1 := by
    apply tight
    intro hz
    have z : (∏ b, M.submatrix u u (σ b) b) = 0 := prod_eq_zero (mem_univ a) hz
    exact ne (by rw [z,mul_zero])
  let count := fun r : ℕ => ∑ x, if g (u x) = r then 1 else 0
  have total (r : ℕ) : count r = endsAt g i j r +
      ((if p = r then 1 else 0) + if 2*h+1-f = r then 1 else 0) := by
    simp only [count,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_bool,ps,qs,endsAt,sum_add_distrib]
    rw [add_assoc, add_comm (if p = r then 1 else 0)]
    rfl
  have opp (r : ℕ) (hr : r ≤ h) : count r = count (2*h+1-r) := by
    unfold count
    rw [← Equiv.sum_comp σ (fun a => if g (u a) = r then 1 else 0)]
    apply sum_congr rfl
    intro x _
    have := edge x
    simp [show g (u (σ x)) = r ↔ g (u x) = 2*h+1-r by omega]
  have shift (r : ℕ) (hr : r ≤ h) : endsAt g i j (2*h+1-r) = endsAt g i j (r+1) := by
    apply sum_congr rfl
    intro a _
    have := pair a
    simp only [show g (i a) = 2*h+1-r ↔ g (j a) = r+1 by omega,
      show g (j a) = 2*h+1-r ↔ g (i a) = r+1 by omega]
    rw [add_comm]
  induction n with
  | zero =>
    have van : endsAt g i j 0 = 0 := by
      apply sum_eq_zero
      intro a _
      have := pair a
      have hi : g (u (σ (inl a))) + g (i a) = 2*h+1 := edge (inl a)
      have hj : g (u (σ (inr (inl a)))) + g (j a) = 2*h+1 := edge (inr (inl a))
      simp [show g (i a) ≠ 0 by omega,show g (j a) ≠ 0 by omega]
    simp [van]
  | succ n ih =>
    have prev := ih (by omega)
    have eq := opp n (by omega)
    rw [total,total,shift n (by omega),ite_eq_right (show p ≠ 2*h+1-n by omega)] at eq
    simp only [show 2*h+1-f = 2*h+1-n ↔ f = n by omega] at eq
    rw [increment,increment,increment]
    omega

/-- Multiplicities in the lower bands and in the middle. The physical
IDs are counted once, even when their two grades coincide. -/
theorem Complementary.band_count (tight : Complementary (2*h+1) g M)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) :
    (∀ b, b ≤ h → Fintype.card {a // min (g (i a)) (g (j a)) = b} =
      (if p < b then 1 else 0) + (if 2*h+1-f < b then 1 else 0) -
        (if f < b then 1 else 0)) ∧
    Fintype.card {a // min (g (i a)) (g (j a)) = h+1} =
      if h < f then 1 else 0 := by
  have counts := tight.ends i j s pair ps qs ph cap nz
  have multiplicity (n : ℕ) (hn : n ≤ h+1) :
      endsAt g i j n =
        Fintype.card {a // min (g (i a)) (g (j a)) = n} * (if n = h+1 then 2 else 1) := by
    rw [Fintype.card_subtype,← smul_eq_mul,← sum_const, sum_filter]
    apply sum_congr rfl
    intro a _
    have := pair a
    split_ifs <;> omega
  constructor
  · intro b hb
    have e := counts b (by omega)
    rw [multiplicity b (by omega),ite_eq_right (show b ≠ h+1 by omega),mul_one] at e
    omega
  · have e := counts (h+1) le_rfl
    rw [multiplicity (h+1) le_rfl,ite_eq_left rfl] at e
    split_ifs at e ⊢ <;> omega


section
variable (tight : Complementary (2*h+1) g M)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0)

include tight pair ps qs cap nz

/-- Every nonzero test ending at f uses exactly f-p records. -/
theorem Complementary.band_length : Fintype.card I + p = f := by
  have bal := tight.balance _ _ nz
  have total : (∑ a, g (i a)) + (∑ a, g (j a)) =
      Fintype.card I * (2*h+1) + Fintype.card I := by
    rw [← sum_add_distrib]
    simp only [pair,sum_const,card_univ,smul_eq_mul,Nat.mul_succ]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,ps,qs,
    Fintype.card_sum,Fintype.card_bool,Nat.add_mul] at bal
  omega

include ph

theorem Complementary.band_low (low : f ≤ h) :
    (∀ b, b ≤ h → Fintype.card {a // min (g (i a)) (g (j a)) = b} =
      if p < b ∧ b ≤ f then 1 else 0) ∧
    Fintype.card {a // min (g (i a)) (g (j a)) = h+1} = 0 := by
  obtain ⟨lo,mid⟩ := tight.band_count i j s pair ps qs ph cap nz
  refine ⟨?_,mid.trans (ite_eq_right (not_lt.mpr low))⟩
  intro b hb
  rw [lo b hb]
  split_ifs <;> omega

theorem Complementary.band_high (high : h < f) :
    (∀ b, b ≤ h → Fintype.card {a // min (g (i a)) (g (j a)) = b} =
      if b ≤ p then 0 else if b ≤ 2*h+1-f then 1 else 2) ∧
    Fintype.card {a // min (g (i a)) (g (j a)) = h+1} = 1 := by
  obtain ⟨lo,mid⟩ := tight.band_count i j s pair ps qs ph cap nz
  refine ⟨?_,mid.trans (ite_eq_left high)⟩
  intro b hb
  rw [lo b hb]
  split_ifs <;> omega

end

end UMP.Shell.Chain
