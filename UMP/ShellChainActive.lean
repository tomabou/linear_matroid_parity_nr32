import UMP.ShellChainMinorGrade

namespace UMP.Shell.Chain
open Matrix Sum Finset
variable {F U I R : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] {d : ℕ} {g b : U → ℕ} {M : Matrix U U F}

theorem Complementary.active_only (h : Complementary d g M)
    (hb : Complementary 1 b M) (odd : d % 2 = 1)
    (i j : I → U) (s : R → U)
    (pair : ∀ a, d < g (i a) + g (j a))
    (same : ∀ a, (g (i a) + b (i a)) % 2 = (g (j a) + b (j a)) % 2)
    (root : ∀ v, (g (s v) + b (s v)) % 2 = 1)
    (hn : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) :
    ∀ a, (g (i a) + b (i a)) % 2 = 1 := by
  let c (u : U) := (g u + b u) % 2
  let w (u : U) := if c u = 1 then d else 2 * g u
  have hw : Complementary (2*d) w M := by
    intro u v ne
    have e := h u v ne
    have f := hb u v ne
    have ce : c u = c v := by unfold c; omega
    simp only [w,ce]
    split <;> omega
  have eq := hw.balance _ _ hn
  have rs (v : R) : w (s v) = d := ite_eq_left (root v)
  have et : (∑ a, (w (i a) + w (j a))) = ∑ _a : I, 2*d := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rs,
      Fintype.card_sum, sum_const,card_univ,smul_eq_mul,add_mul] at eq
    rw [mul_left_comm (Fintype.card R) 2 d] at eq
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    omega
  intro a
  change c (i a) = 1
  by_contra bad
  have step (k : I) : w (i k) + w (j k) =
      if c (i k) = 1 then d+d else 2*(g (i k)+g (j k)) := by
    have e : c (i k) = c (j k) := same k
    simp only [w, ← e]
    split <;> omega
  apply (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ)
    (f := fun _ : I => 2*d) (g := fun k => w (i k) + w (j k)) ?_ ?_)) et.symm
  · intro k _
    rw [step]
    have := pair k
    split <;> omega
  · exact ⟨a,mem_univ _,by rw [step,ite_eq_right bad]; have := pair a; omega⟩

end UMP.Shell.Chain
