import UMP.PanelsSelect

/-!
# Restoring an entire exchange in small panels

A run has actual intermediate bases with the same labels. The incoming
columns may be reordered among the changed labels. Every step applies
the exact four-block formula to any additional columns.
-/

namespace UMP.Panels

open Matrix Module Augment
noncomputable section

variable {F V I P Q R : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [DecidableEq I]

/-- The numerical statement for a step includes the vacated columns. -/
def Update [Fintype P] [DecidableEq P]
    (B C : Basis I F V) (u : P ⊕ Q ≃ I) (fresh : P → V) : Prop :=
  ∀ {K : Type} (v : K → V),
    coords C u (Sum.elim (B ∘ u ∘ Sum.inl) v) =
      pivot (coords B (u ∘ Sum.inl) fresh) (coords B (u ∘ Sum.inl) v)
        (coords B (u ∘ Sum.inr) fresh) (coords B (u ∘ Sum.inr) v)

/-- A certified sequence of positive-width basis replacements. -/
inductive Run (b : ℕ) : Basis I F V → Basis I F V → ℕ → Prop where
  | stop (B : Basis I F V) : Run b B B 0
  | step {B C D : Basis I F V} {m : ℕ} {P Q : Type}
      [Fintype P] [DecidableEq P]
      (u : P ⊕ Q ≃ I) (fresh : P → V)
      (hw : 0 < Fintype.card P) (hb : Fintype.card P ≤ b)
      (hd : (coords B (u ∘ Sum.inl) fresh).det ≠ 0)
      (hn : ∀ i, C (u (.inl i)) = fresh i)
      (ho : ∀ i, C (u (.inr i)) = B (u (.inr i)))
      (hu : Update B C u fresh) (tail : Run b C D m) : Run b B D (m+1)

variable [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem one_panel (B : Basis I F V) (u : P ⊕ Q ≃ I) (fresh : P → V)
    (hd : (coords B (u ∘ Sum.inl) fresh).det ≠ 0) :
    ∃ C : Basis I F V, (∀ i, C (u (.inl i)) = fresh i) ∧
      (∀ i, C (u (.inr i)) = B (u (.inr i))) ∧ Update B C u fresh := by
  let v := Sum.elim fresh (B ∘ u ∘ Sum.inr)
  let B' := B.reindex u.symm
  have he : chart B' v = fromBlocks (coords B (u ∘ Sum.inl) fresh)
      (0 : Matrix P Q F) (coords B (u ∘ Sum.inr) fresh) 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [B', v, coords, chart, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hl : LinearIndependent F v := by
    rw [← chart_det_iff B', he, det_fromBlocks_zero₁₂, det_one, mul_one]
    exact hd
  let := Module.Finite.of_basis B
  let C := (basisOfLinearIndependentOfCardEqFinrank' v hl
    (finrank_eq_card_basis B').symm).reindex u
  have hc (i) : C (u i) = v i := by
    simp [C, Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨C,fun i => hc (.inl i),fun i => hc (.inr i),?_⟩
  intro K w
  exact coordinates_after B C u u w fresh (fun i => hc (.inl i)) (fun i => hc (.inr i)) hd

omit [DecidableEq I] [Fintype Q] [DecidableEq Q] in
/-- The unswapped rows of the prescribed exchange read exactly the
Schur complement after the first update. -/
theorem Update.remainder {B C : Basis I F V} {u : P ⊕ (Q ⊕ R) ≃ I}
    {fresh : P → V} (h : Update B C u fresh) (v : Q → V) :
    coords C (fun i => u (.inr (.inl i))) v =
    schur (coords B (Sum.elim (u ∘ Sum.inl) (fun i => u (.inr (.inl i))))
      (Sum.elim fresh v)) := by
  ext i j
  exact congrArg (fun M => M (.inr (.inl i)) (.inr j)) (h v)

variable {J : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]

def firstOrder (rows : J ⊕ R ≃ I) (u : P ⊕ Q ≃ J) : P ⊕ (Q ⊕ R) ≃ I :=
  (Equiv.sumAssoc P Q R).symm.trans ((u.sumCongr (Equiv.refl R)).trans rows)

def restOrder (rows : J ⊕ R ≃ I) (u : P ⊕ Q ≃ J) : Q ⊕ (P ⊕ R) ≃ I :=
  firstOrder rows ((Equiv.sumComm Q P).trans u)

theorem split_panel (B : Basis I F V) (rows : J ⊕ R ≃ I) (fresh : J → V)
    (hd : (coords B (rows ∘ Sum.inl) fresh).det ≠ 0) (u : P ⊕ Q ≃ J) :
    ∃ (v : P ⊕ Q ≃ J) (C : Basis I F V),
      (coords B (firstOrder rows u ∘ Sum.inl) (fresh ∘ v ∘ Sum.inl)).det ≠ 0 ∧
      (∀ i, C (firstOrder rows u (.inl i)) = fresh (v (.inl i))) ∧
      (∀ i, C (firstOrder rows u (.inr i)) = B (firstOrder rows u (.inr i))) ∧
      Update B C (firstOrder rows u) (fresh ∘ v ∘ Sum.inl) ∧
      (coords C (restOrder rows u ∘ Sum.inl) (fresh ∘ v ∘ Sum.inr)).det ≠ 0 := by
  obtain ⟨v,hu,hs⟩ := small_pivot hd u
  obtain ⟨C,hn,ho,hup⟩ :=
    one_panel B (firstOrder rows u) (fresh ∘ v ∘ Sum.inl) hu
  refine ⟨v,C,hu,hn,ho,hup,?_⟩
  have e : coords C (restOrder rows u ∘ Sum.inl) (fresh ∘ v ∘ Sum.inr) =
      schur ((coords B (rows ∘ Sum.inl) fresh).submatrix u v) := by
    exact hup.remainder (fresh ∘ v ∘ Sum.inr)
  exact e.symm ▸ hs

/-- A capacity of k blocks of width b suffices. -/
theorem run_of_capacity (B : Basis I F V) (rows : J ⊕ R ≃ I) (fresh : J → V)
    (hd : (coords B (rows ∘ Sum.inl) fresh).det ≠ 0)
    {b k : ℕ} (hb : 0 < b) (hk : Fintype.card J ≤ b * k) :
    ∃ (m : ℕ) (D : Basis I F V) (σ : Equiv.Perm J), m ≤ k ∧ Run b B D m ∧
      (∀ i, D (rows (.inl i)) = fresh (σ i)) ∧
      (∀ i, D (rows (.inr i)) = B (rows (.inr i))) := by
  induction k generalizing J R B with
  | zero =>
    have h : IsEmpty J := Fintype.card_eq_zero_iff.mp (by simpa using hk)
    exact ⟨0,B,Equiv.refl _,le_rfl,.stop _,fun i => (h.false i).elim,fun _ => rfl⟩
  | succ k ih =>
    by_cases hj : Fintype.card J = 0
    · have h := Fintype.card_eq_zero_iff.mp hj
      exact ⟨0,B,Equiv.refl _,Nat.zero_le _,.stop _,fun i => (h.false i).elim,fun _ => rfl⟩
    let p := min b (Fintype.card J)
    let q := Fintype.card J - p
    let u : Fin p ⊕ Fin q ≃ J := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      unfold q p
      omega)
    obtain ⟨v,C,hdet,hn,ho,hup,hrest⟩ := split_panel B rows fresh hd u
    have hk' : Fintype.card (Fin q) ≤ b * k := by
      rw [Fintype.card_fin]
      rw [Nat.mul_succ] at hk
      unfold q p
      omega
    obtain ⟨m,D,τ,hm,hr,hnew,hstay⟩ := ih C (restOrder rows u) (fresh ∘ v ∘ Sum.inr) hrest hk'
    let σ := u.symm.trans (((Equiv.refl (Fin p)).sumCongr τ).trans v)
    have hlo : 0 < Fintype.card (Fin p) := by rw [Fintype.card_fin]; unfold p; omega
    have hhi : Fintype.card (Fin p) ≤ b := by rw [Fintype.card_fin]; exact min_le_left _ _
    refine ⟨m+1,D,σ,Nat.succ_le_succ hm,
      .step (firstOrder rows u) (fresh ∘ v ∘ Sum.inl) hlo hhi hdet hn ho hup hr,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := u.surjective i
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
      cases j with
      | inl j => exact (hstay (.inl j)).trans (hn j)
      | inr j => exact hnew j
    · intro i
      exact (hstay (.inr i)).trans (ho (.inr i))

/-- The width-b update uses at most ceil(|J| / b) numerical pivots,
including the boundary case of an empty exchange. -/
theorem restore (B : Basis I F V) (rows : J ⊕ R ≃ I) (fresh : J → V)
    (hd : (coords B (rows ∘ Sum.inl) fresh).det ≠ 0)
    {b : ℕ} (hb : 0 < b) :
    ∃ (m : ℕ) (D : Basis I F V) (σ : Equiv.Perm J),
      m ≤ (Fintype.card J + b - 1) / b ∧ Run b B D m ∧
      (∀ i, D (rows (.inl i)) = fresh (σ i)) ∧
      (∀ i, D (rows (.inr i)) = B (rows (.inr i))) := by
  apply run_of_capacity B rows fresh hd hb
  have h := Nat.lt_mul_div_succ (Fintype.card J + b - 1) hb
  rw [Nat.mul_succ] at h
  omega

end
end UMP.Panels
