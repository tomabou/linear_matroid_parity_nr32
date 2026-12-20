import UMP.ShellBorderLocality

/-!
# An unconditional test by printed columns of maximal walls

In this test no global balance proof or chosen matching is an input to
the matrix. Each wall can independently return the zero vector.
-/
namespace UMP.Shell.Border.Cuts
open UMP.Shell.Contact Matrix Finset Sum

variable {V I T F : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] [Field F]
    (G : I → Gate V) (u v : T → V) (l : List (Gate V)) (M : Matrix T T F) (showAt : V → Bool)

noncomputable def report : Matrix (T ⊕ T) (I ⊕ Ext G u v) F :=
  Matrix.of fun x => Sum.elim (fun i => column G u v l M showAt i x)
    (fun e => if x = e.val then 1 else 0)

noncomputable def test :=
  let R := report G u v l M showAt
  Rᵀ * alt M * R

variable {G u v l M showAt}

noncomputable def liftRows (h : ∀ i, (G i).Balanced u v) :
    Matrix (T ⊕ T) (Rows (Small G u v) (Ext G u v)) F :=
  Matrix.of fun x z => if x = left h z then 1 else 0

omit [DecidableEq I] [Fintype I] in
theorem liftRows_outer (h : ∀ i, (G i).Balanced u v) :
    (liftRows h)ᵀ * alt M * liftRows h = outer G u v h M := by
  ext x y
  simp [mul_apply, liftRows,outer]

variable (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H)
    (conf : Isolated G u v M showAt)
    (h : ∀ i, (G i).Balanced u v) (b : ∀ g ∈ l, g.Balanced u v)

include sep cover b in
theorem report_eq :
    report G u v l M showAt = liftRows h *
      display (internal G u v h (Gate.mask l u v M)) (retain h l showAt) (Ext G u v) := by
  ext x y
  cases y with
  | inr e =>
    by_cases eq : x = e.val <;> simp [report,mul_apply,outside_display,liftRows,left,eq]
  | inl i =>
    simp only [report,of_apply,Sum.elim_inl,column_ok sep cover h b,mul_apply,
      Fintype.sum_sum_type,Fintype.sum_sigma]
    simp [display,liftRows,left,-Fintype.sum_option]
    apply sum_congr rfl
    intro k _
    by_cases e : x = big G u v i (expand h i k) <;> simp [e]

include sep cover conf b in
theorem test_eq :
    test G u v l M showAt = condensed G u v h (Gate.mask l u v M) := by
  rw [condensed_surface h sep cover conf]
  simp only [test,surface]
  rw [report_eq sep cover h b,transpose_mul,← liftRows_outer]
  simp only [Matrix.mul_assoc]

include cover in
theorem test_bad {g : Gate V} (m : g ∈ l) (bad : ¬g.Balanced u v) :
    (test G u v l M showAt).det = 0 := by
  obtain ⟨i,s⟩ := cover g m
  apply det_eq_zero_of_column_eq_zero (inl i)
  intro j
  simp [test,mul_apply,report,column_bad i m s bad]

include sep cover conf in
theorem report_iff (mem : ∀ i, G i ∈ l) (valid : ∀ g ∈ l, g.Valid u v M) :
    M.det ≠ 0 ↔ (test G u v l M showAt).det ≠ 0 := by
  rw [contract_iff G mem sep valid]
  constructor
  · rintro ⟨a,nz⟩
    rwa [test_eq sep cover conf (fun i => a _ (mem i)) a]
  · intro nz
    have a : ∀ g ∈ l, g.Balanced u v :=
      fun g m => of_not_not (fun n => nz (test_bad cover m n))
    exact ⟨a,by rwa [← test_eq sep cover conf _ a]⟩

end UMP.Shell.Border.Cuts
