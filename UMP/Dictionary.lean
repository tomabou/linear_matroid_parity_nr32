import UMP.AugmentBasesDef

/-!
# The fundamental matrix of an actual completed parity basis

Rows refer to the selected *input* columns and surviving identity singletons.
We keep all input columns in the numerical table, so the basis columns are
unit columns. An exchange minor only reads the new input columns. The theorem
'minor_iff' allows any enumeration of those columns.
-/

namespace UMP.Dictionary

open Finset Module Augment

noncomputable section

variable {r n : ℕ} {F : Type} [Field F] {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

abbrev Index (s : Selection n) (Z : Finset (Fin r)) := (↥s × Bool) ⊕ ↥Z

abbrev Fresh (s t : Selection n) := ↥(t \ s) × Bool

def name (j : Fresh s t) : Fin n × Bool := (j.1.val, j.2)

def fundamental (h : Completed A s Z) : Matrix (Index s Z) (Fin n × Bool) F :=
  Matrix.of fun i j => h.basis.equivFun (fun x => A x j) i

theorem unit_column (h : Completed A s Z) (j : ↥s × Bool) (i : Index s Z) :
    fundamental h i (j.1.val, j.2) = if Sum.inl j = i then 1 else 0 := by
  change h.basis.equivFun (augmentedColumns A s Z (Sum.inl j)) i = _
  rw [← h.basis_apply, Basis.equivFun_self]

def baseMatrix (A : PairMatrix F r n) (e : Fin r ≃ Index s Z) :
    Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => augmentedColumns A s Z (e j) i

theorem base_unit (h : Completed A s Z) (e : Fin r ≃ Index s Z) :
    IsUnit (baseMatrix A e).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.1.comp e e.injective

theorem realization (h : Completed A s Z) (e : Fin r ≃ Index s Z) :
    baseMatrix A e * (fundamental h).submatrix e id = A := by
  ext i j
  have rep := congrFun (h.basis.sum_repr (fun x => A x j)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h.basis_apply] at rep
  rw [Matrix.mul_apply, ← rep]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  simp only [baseMatrix, fundamental, Matrix.of_apply, Matrix.submatrix_apply,
    id_eq, Basis.equivFun_apply, mul_comm]

/-- This table is exactly the usual inverse-based fundamental matrix. -/
theorem inverse_formula (h : Completed A s Z) (e : Fin r ≃ Index s Z) :
    (fundamental h).submatrix e id = (baseMatrix A e)⁻¹ * A := by
  calc
    _ = ((baseMatrix A e)⁻¹ * baseMatrix A e) * (fundamental h).submatrix e id := by
      rw [Matrix.nonsing_inv_mul _ (base_unit h e), Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, realization]

def emptyIndex (r n : ℕ) :
    Fin r ≃ Index (∅ : Selection n) (univ : Finset (Fin r)) :=
  { toFun := fun i => .inr ⟨i,mem_univ i⟩
    invFun := Sum.elim (fun p => (Finset.notMem_empty _ p.1.property).elim) Subtype.val
    left_inv := fun _ => rfl
    right_inv := by
      rintro (p | z)
      · exact (Finset.notMem_empty _ p.1.property).elim
      · rfl }

theorem initial (A : PairMatrix F r n) : Completed A ∅ univ := by
  refine ⟨?_, by simp⟩
  have eq : augmentedColumns A ∅ univ =
      (Pi.basisFun F (Fin r)) ∘ (emptyIndex r n).symm := by
    funext i
    cases i with
    | inl i => exact (Finset.notMem_empty _ i.1.property).elim
    | inr i => exact (Pi.basisFun_apply F (Fin r) i.val).symm
  rw [eq]
  exact (Pi.basisFun F (Fin r)).linearIndependent.comp _ (emptyIndex r n).symm.injective

theorem initial_table (A : PairMatrix F r n) :
    (fundamental (initial A)).submatrix (emptyIndex r n) id = A := by
  have b : baseMatrix A (emptyIndex r n) = 1 := by
    ext i j
    change (Pi.single j (1 : F) : Fin r → F) i = _
    simp [Pi.single_apply, Matrix.one_apply]
  have a := realization (initial A) (emptyIndex r n)
  rwa [b, Matrix.one_mul] at a

/-- The exact old rows removed by a transition to (t,W). -/
def removed (s t : Selection n) (Z W : Finset (Fin r)) : Finset (Index s Z) :=
  univ.filter (fun x => Sum.elim (fun p : ↥s × Bool => decide (p.1.val ∉ t))
    (fun z : ↥Z => decide (z.val ∉ W)) x)

@[simp] theorem removed_real (p : ↥s × Bool) :
    Sum.inl p ∈ removed s t Z W ↔ p.1.val ∉ t := by simp [removed]

@[simp] theorem removed_single (z : ↥Z) :
    Sum.inr z ∈ removed s t Z W ↔ z.val ∉ W := by simp [removed]

theorem removal_count (s t : Selection n) (Z W : Finset (Fin r)) :
    (removed s t Z W).card = 2 * (s \ t).card + (Z \ W).card := by
  have count {m : ℕ} (B C : Finset (Fin m)) :
      (∑ i : ↥B, if i.val ∉ C then (1 : ℕ) else 0) = (B \ C).card := by
    rw [Finset.sum_coe_sort B (fun i => if i ∉ C then (1 : ℕ) else 0)]
    simp only [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, sum_const, smul_eq_mul,
      mul_one]
  unfold removed
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, decide_eq_true_eq,
    Finset.sum_add_distrib, count, two_mul]

theorem dimensions (h : Completed A s Z) (hW : W ⊆ Z) :
    Fintype.card ↥(removed s t Z W) = Fintype.card (Fresh s t) ↔
    2*t.card + W.card = r := by
  have a := Finset.card_sdiff_add_card_inter s t
  have b := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at b
  have c := Finset.card_le_card hW
  have d := h.2
  simp only [Fresh, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
    removal_count, card_sdiff_of_subset hW]
  omega

variable (h : Completed A s Z) (e : ↥(removed s t Z W) ≃ Fresh s t)

def minor : Matrix ↥(removed s t Z W) ↥(removed s t Z W) F :=
  (fundamental h).submatrix Subtype.val (name ∘ e)

/-- The temporary family only needs to be specified on the replacement rows. -/
def donor (A : PairMatrix F r n) (e : ↥(removed s t Z W) ≃ Fresh s t) :
    Index s Z → Fin r → F :=
  fun x => if hx : x ∈ removed s t Z W then fun i => A i (name (e ⟨x,hx⟩)) else 0

def after : Index s Z → Fin r → F :=
  exchange h.basis (donor A e) 1 (removed s t Z W)

theorem after_changed (j : ↥(removed s t Z W)) :
    after h e j.val = fun i => A i (name (e j)) := by
  simp [after, exchange, donor, j.property]

theorem after_kept {x : Index s Z} (hx : x ∉ removed s t Z W) :
    after h e x = augmentedColumns A s Z x := by simp [after, exchange, hx]

theorem after_range (hW : W ⊆ Z) :
    Set.range (after h e) = Set.range (augmentedColumns A t W) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ removed s t Z W
    · rw [after_changed h e ⟨x,hx⟩]
      let p := e ⟨x,hx⟩
      exact ⟨.inl (⟨p.1.val, (mem_sdiff.mp p.1.property).1⟩, p.2), rfl⟩
    rw [after_kept h e hx]
    cases x with
    | inl p =>
      have ht : p.1.val ∈ t := by simpa using hx
      exact ⟨.inl (⟨p.1.val,ht⟩,p.2), rfl⟩
    | inr z =>
      have hw : z.val ∈ W := by simpa using hx
      exact ⟨.inr ⟨z.val,hw⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    cases p with
    | inl p =>
      by_cases hp : p.1.val ∈ s
      · let x : Index s Z := .inl (⟨p.1.val,hp⟩, p.2)
        have hn : x ∉ removed s t Z W := by simp [x,p.1.property]
        exact ⟨x,after_kept h e hn⟩
      · let j : Fresh s t := (⟨p.1.val,mem_sdiff.mpr ⟨p.1.property,hp⟩⟩,p.2)
        refine ⟨(e.symm j).val, ?_⟩
        rw [after_changed, Equiv.apply_symm_apply]
        rfl
    | inr z =>
      let x : Index s Z := .inr ⟨z.val,hW z.property⟩
      have hn : x ∉ removed s t Z W := by simp [x,z.property]
      exact ⟨x,after_kept h e hn⟩

theorem minor_det :
    (chart h.basis (after h e)).det = (minor h e).det := by
  unfold after
  rw [exchange_det]
  congr 1
  ext i j
  simp [chart, minor, fundamental, donor, j.property]

/-- The exchange changes exactly the removed rows. Its minor can be ordered
by any bijection to the two endpoints of every newly added input pair. -/
theorem minor_iff (hW : W ⊆ Z) :
    (minor h e).det ≠ 0 ↔ Completed A t W := by
  have ht := (dimensions h hW).mp (Fintype.card_congr e)
  rw [← minor_det h e, chart_det_iff, Completed, and_iff_left ht,
    linearIndependent_iff_card_eq_finrank_span,
    linearIndependent_iff_card_eq_finrank_span, after_range h e hW]
  have hs := h.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  rw [show s.card * 2 + Z.card = t.card * 2 + W.card by omega]

def PivotOK (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) : Prop :=
  W ⊆ Z ∧ ∃ e : ↥(removed s t Z W) ≃ Fresh s t, (minor h e).det ≠ 0

theorem pivot_iff : PivotOK h t W ↔ W ⊆ Z ∧ Completed A t W := by
  constructor
  · rintro ⟨hw, e', hp⟩
    exact ⟨hw,(minor_iff h e' hw).mp hp⟩
  · rintro ⟨hw,ht⟩
    let f := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr ht.2)
    exact ⟨hw,f,(minor_iff h f hw).mpr ht⟩

theorem sound (ok : PivotOK h t W) (hd : (Z \ W).card = 2) :
    Gain A s t ∧ (removed s t Z W).card = distance s t + 1 := by
  obtain ⟨hw,ht⟩ := (pivot_iff h).mp ok
  have a := h.2
  have b := ht.2
  have c := card_le_card hw
  rw [card_sdiff_of_subset hw] at hd
  have gain : Gain A s t := ⟨ht.independent, by omega⟩
  rw [removal_count, gain.length, card_sdiff_of_subset hw]
  exact ⟨gain, by omega⟩

end
end UMP.Dictionary
