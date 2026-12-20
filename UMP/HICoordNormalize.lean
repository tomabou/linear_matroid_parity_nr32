import UMP.HIInput

/-!
# Reuse a completed dictionary without choosing new singleton labels

The coordinate change is confined to proofs. A slot at a surviving singleton
keeps its old number. All other slots receive the selected input columns.
-/

namespace UMP.Dictionary.Coord
open Augment Finset Cover

noncomputable section

variable {F : Type} [Field F] {r n : ℕ}
  {s t u : Selection n} {Z W : Finset (Fin r)} {A : PairMatrix F r n}

def freeSlots (h : Completed A s Z) : { i : Fin r // i ∉ Z } ≃ ↥s × Bool :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i => i ∈ Z)]
    have hz : Fintype.card {i // i ∈ Z} = Z.card := Fintype.card_coe Z
    rw [hz,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    have := h.2
    omega)

def slots (h : Completed A s Z) : Fin r ≃ Index s Z :=
  ((Equiv.sumCompl (fun i => i ∈ Z)).symm.trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCongr (freeSlots h) (Equiv.refl _))

theorem slots_fixed (h : Completed A s Z) (z : ↥Z) :
    slots h z.val = .inr z := by
  unfold slots
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_pos (p := fun i => i ∈ Z) z]
  rfl

def normal (h : Completed A s Z) : PairMatrix F r n := (fundamental h).submatrix (slots h) id

def change (h : Completed A s Z) : Matrix (Fin r) (Fin r) F := baseMatrix A (slots h)

theorem invertible (h : Completed A s Z) : IsUnit (change h).det := base_unit h _

theorem recover (h : Completed A s Z) : change h * normal h = A := realization h _

theorem fixes (h : Completed A s Z) {i : Fin r} (hi : i ∈ Z) :
    (change h).mulVecLin (Pi.single i 1) = Pi.single i 1 := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  change augmentedColumns A s Z (slots h i) = _
  rw [slots_fixed h ⟨i,hi⟩]
  rfl

theorem rank (h : Completed A s Z) : (normal h).rank = A.rank := by
  apply le_antisymm
  · exact (congrArg Matrix.rank (inverse_formula h (slots h))).le.trans
      (Matrix.rank_mul_le_right _ _)
  · exact (congrArg Matrix.rank (recover h)).ge.trans (Matrix.rank_mul_le_right _ _)

theorem admissible (h : Completed A s Z) : Admissible (normal h) ↔ Admissible A := by
  rw [Admissible,rank h,Admissible]

theorem lin (h : Completed A s Z) {ι : Type} (v : ι → Fin r → F) :
    LinearIndependent F v ↔ LinearIndependent F ((change h).mulVecLin ∘ v) := by
  have inj : Function.Injective (change h).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (invertible h))
  exact ⟨fun hv => hv.map' _ (LinearMap.ker_eq_bot.mpr inj),LinearIndependent.of_comp _⟩

theorem input (h : Completed A s Z) (t : Selection n) :
    (change h).mulVecLin ∘ columns (normal h) t = columns A t := by
  funext p i
  exact congrFun (congrFun (recover h) i) (p.1.val,p.2)

theorem independent (h : Completed A s Z) (t : Selection n) :
    Independent (normal h) t ↔ Independent A t := by
  rw [Independent,lin h,input,Independent]

theorem augmented (h : Completed A s Z) (t : Selection n) (hw : W ⊆ Z) :
    (change h).mulVecLin ∘ augmentedColumns (normal h) t W = augmentedColumns A t W := by
  funext x
  cases x with
  | inl i => exact congrFun (input h t) i
  | inr z => exact fixes h (hw z.property)

theorem completed (h : Completed A s Z) (t : Selection n) (hw : W ⊆ Z) :
    Completed (normal h) t W ↔ Completed A t W := by
  rw [Completed,lin h,augmented h _ hw,Completed]

theorem gain (h : Completed A s Z) (t u : Selection n) :
    Gain (normal h) t u ↔ Gain A t u := by rw [Gain,independent,Gain]

theorem shortest (h : Completed A s Z) (t u : Selection n) :
    Shortest (normal h) t u ↔ Shortest A t u := by
  simp only [Shortest,gain h]

theorem ready (h : Completed A s Z) (a : ℕ) (t : Selection n) :
    Layers.Ready (normal h) a t ↔ Layers.Ready A a t := by
  simp only [Layers.Ready,independent h,gain h]

theorem optimal (h : Completed A s Z) (t : Selection n) :
    Optimal (normal h) t ↔ Optimal A t := by simp only [Optimal,independent h]

theorem route (h : Completed A s Z) (t u : Selection n) (l : List (Selection n)) :
    Route (normal h) t l u ↔ Route A t l u := by
  constructor
  · intro r
    induction r with
    | halt ht hn =>
      exact .halt ((independent h _).mp ht) (by simpa only [gain h] using hn)
    | advance ht step _ ih =>
      exact .advance ((independent h _).mp ht) ((shortest h _ _).mp step) ih
  · intro r
    induction r with
    | halt ht hn =>
      exact .halt ((independent h _).mpr ht) (by simpa only [gain h] using hn)
    | advance ht step _ ih =>
      exact .advance ((independent h _).mpr ht) ((shortest h _ _).mpr step) ih

/-- Coordinates computed in *any later* basis agree as long as its
singleton columns are among those fixed by the coordinate change. -/
theorem same_table (h : Completed A s Z) (hw : W ⊆ Z) (g : Completed A t W)
    (g' : Completed (normal h) t W) : fundamental g' = fundamental g := by
  let e := slots g
  have eq : change h * baseMatrix (normal h) e = baseMatrix A e := by
    ext i j
    exact congrFun (congrFun (augmented h t hw) (e j)) i
  have ha : baseMatrix A e * (fundamental g').submatrix e id = A := by
    rw [← eq,Matrix.mul_assoc,realization g',recover]
  have hb : (fundamental g').submatrix e id = (fundamental g).submatrix e id := by
    have hc := congrArg (fun X => (baseMatrix A e)⁻¹ * X) ha
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (base_unit g e), Matrix.one_mul] at hc
    exact hc.trans (inverse_formula g e).symm
  ext i j
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq] using
    congrFun (congrFun hb (e.symm i)) j

/-- In normalized coordinates a selected column occupies the unit
position assigned to it by the inverse slot map. -/
theorem unit (h : Completed A s Z) (p : ↥s × Bool) :
    columns (normal h) s p = Pi.single ((slots h).symm (.inl p)) 1 := by
  funext i
  change fundamental h (slots h i) (p.1.val,p.2) = _
  rw [unit_column,Pi.single_apply]
  simp only [Equiv.symm_apply_eq,eq_comm (a := i)]

/-- A second completion would repeat one of these unit columns. -/
theorem unique (h : Completed A s Z) (g : Completed (normal h) s W) :
    W = Z := by
  refine eq_of_subset_of_card_le ?_ (by have := h.2; have := g.2; omega)
  intro i hi
  cases e : slots h i with
  | inr z =>
    have eq := (slots h).injective (e.trans (slots_fixed h z).symm)
    exact eq.symm ▸ z.property
  | inl p =>
    have eq : augmentedColumns (normal h) s W (.inl p) =
        augmentedColumns (normal h) s W (.inr ⟨i,hi⟩) := by
      change columns (normal h) s p = Pi.single i 1
      rw [unit,← e,Equiv.symm_apply_apply]
    exact (Sum.inl_ne_inr (g.1.injective eq)).elim

variable [DecidableEq F]

theorem active (h : Completed A s Z) : Blocks.active (normal h) s = Z :=
  unique h (Certified.table_spec ((independent h s).mpr h.independent)).choose

theorem table (h : Completed A s Z) :
    cast (congrArg (fun W => Three.Data s W F) (active h)) (Blocks.table (normal h) s)
      = fundamental h := by
  obtain ⟨g,hg⟩ := Certified.table_spec ((independent h s).mpr h.independent)
  rw [hg]
  suffices ∀ (W : Finset (Fin r)) (g : Completed (normal h) s W) (e : W = Z),
      cast (congrArg (fun U => Three.Data s U F) e) (fundamental g) = fundamental h from
    this _ g (active h)
  rintro _ g rfl
  exact same_table h (Subset.refl _) h g

end
end UMP.Dictionary.Coord
