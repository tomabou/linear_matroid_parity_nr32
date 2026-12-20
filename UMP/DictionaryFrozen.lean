import UMP.DictionaryRun
import UMP.FrozenHI

/-!
# Actual exchange minors in the frozen chart

Retain the original names of each real column, each singleton and the two
ends of each inserted pair. Dummies have a fixed tip-first order in the
support, independent of which endpoint supplies the matrix row.
-/

namespace UMP.Dictionary

open Finset Augment

noncomputable section

variable {F : Type} [Field F] {r n a : ℕ} {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

abbrev Vertex (n r a : ℕ) := (Fin n × Bool) ⊕ Fin r ⊕ (Fin a × Bool)

def old (i : Index s Z) : Vertex n r a :=
  Sum.elim (fun p => Sum.inl (p.1.val, p.2)) (fun j => Sum.inr (.inl j.val)) i

def extra (p : Fin a × Bool) : Vertex n r a := .inr (.inr p)

def touched (s t : Selection n) : Selection n := (s \ t) ∪ (t \ s)

def realPair (i : Fin n) : Vertex n r a × Vertex n r a :=
  (.inl (i,false), .inl (i,true))

def dummyPair (i : Fin a) : Vertex n r a × Vertex n r a :=
  (extra (i,false), extra (i,true))

theorem old_inj : Function.Injective (old (s := s) (Z := Z) (a := a)) := by
  rintro (⟨⟨i,hi⟩,b⟩ | ⟨j,hj⟩) (⟨⟨k,hk⟩,c⟩ | ⟨l,hl⟩) he <;>
    simp [old] at he ⊢ <;> exact he

theorem name_inj : Function.Injective (name (s := s) (t := t)) := by
  rintro ⟨⟨i,hi⟩,b⟩ ⟨⟨j,hj⟩,c⟩ he
  simpa [name] using he

theorem realPair_inj : Function.Injective (realPair (n := n) (r := r) (a := a)) := by
  intro i j he
  simpa [realPair] using he

theorem dummyPair_inj : Function.Injective (dummyPair (n := n) (r := r) (a := a)) := by
  intro i j he
  simpa [dummyPair,extra] using he

variable (e : ↥(removed s t Z W) ≃ Fresh s t) (side : Fin a → Bool)

def view : Frozen.Selection (Vertex n r a) (↥(removed s t Z W) ⊕ Fin a) where
  row := Sum.elim (fun i => old i.val) (fun j => extra (j,side j))
  col := Sum.elim (fun i => .inl (name (e i))) (fun j => extra (j,!(side j)))
  row_injective := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (Subtype.ext (old_inj eq))
    · rcases i with ⟨p | z,h⟩ <;> simp [old,extra] at eq
    · rcases j with ⟨p | z,h⟩ <;> simp [old,extra] at eq
    · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq)))
  col_injective := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (e.injective (name_inj (Sum.inl.inj eq)))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq)))
  disjoint := by
    rintro (i|i) (j|j) eq
    · rcases i with ⟨p|z,h⟩
      · have he : p.1.val = (e j).1.val := congrArg Prod.fst (Sum.inl.inj eq)
        exact (mem_sdiff.mp (e j).1.property).2 (he ▸ p.1.property)
      · contradiction
    · rcases i with ⟨p|z,h⟩ <;> simp [old,extra] at eq
    · contradiction
    · have he : (i,side i) = (j,!(side j)) := Sum.inr.inj (Sum.inr.inj eq)
      have : i = j := congrArg Prod.fst he
      subst j
      simp at he

def support : Frozen.Support (Vertex n r a) where
  vertices := (view e side).vertices
  singles := (Z \ W).image (fun z => .inr (.inl z))
  real := (touched s t).image realPair
  dummy := univ.image dummyPair

theorem real_count : (support e side).real.card = distance s t := by
  have disj : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  rw [support, card_image_of_injective _ realPair_inj, touched, card_union_of_disjoint disj]
  rfl

theorem single_count : (support e side).singles.card = (Z \ W).card := by
  exact card_image_of_injective _ (fun _ _ he => Sum.inl.inj (Sum.inr.inj he))

theorem mem_view_real (i : Fin n) (b : Bool) :
    Sum.inl (i,b) ∈ (view e side).vertices ↔ i ∈ touched s t := by
  rw [Frozen.Selection.vertices,mem_union,mem_image,mem_image,touched,mem_union]
  constructor
  · rintro (⟨(⟨(⟨⟨j,hj⟩,c⟩ | z),h⟩ | k),_,eq⟩ | ⟨(p|k),_,eq⟩)
    · have ee : (j,c) = (i,b) := Sum.inl.inj eq
      cases ee
      exact Or.inl (mem_sdiff.mpr ⟨hj,removed_real _ |>.mp h⟩)
    · contradiction
    · contradiction
    · have ee : (e p).1.val = i := congrArg Prod.fst (Sum.inl.inj eq)
      exact Or.inr (ee ▸ (e p).1.property)
    · contradiction
  · rintro (h|h)
    · obtain ⟨hs,ht⟩ := mem_sdiff.mp h
      exact Or.inl ⟨.inl ⟨.inl (⟨i,hs⟩,b), (removed_real _).mpr ht⟩,mem_univ _,rfl⟩
    · refine Or.inr ⟨.inl (e.symm (⟨i,h⟩,b)),mem_univ _,?_⟩
      simp [view,name]

theorem mem_view_single (i : Fin r) :
    Sum.inr (Sum.inl i) ∈ (view e side).vertices ↔ i ∈ Z \ W := by
  rw [Frozen.Selection.vertices,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨(⟨(p | ⟨j,hj⟩),h⟩ | k),_,eq⟩ | ⟨(p|k),_,eq⟩)
    · contradiction
    · have ee : j = i := Sum.inl.inj (Sum.inr.inj eq)
      subst j
      exact mem_sdiff.mpr ⟨hj,(removed_single _).mp h⟩
    · simp [view,extra] at eq
    · contradiction
    · simp [view,extra] at eq
  · intro hi
    obtain ⟨hz,hw⟩ := mem_sdiff.mp hi
    exact Or.inl ⟨.inl ⟨.inr ⟨i,hz⟩,(removed_single _).mpr hw⟩,mem_univ _,rfl⟩

theorem mem_view_dummy (j : Fin a) (b : Bool) :
    extra (j,b) ∈ (view e side).vertices := by
  rw [Frozen.Selection.vertices,mem_union,mem_image,mem_image]
  by_cases h : b = side j
  · exact Or.inl ⟨.inr j,mem_univ _,by rw [h]; rfl⟩
  · have h' : b = !(side j) := by cases b <;> cases hs : side j <;> simp_all
    exact Or.inr ⟨.inr j,mem_univ _,by rw [h']; rfl⟩

theorem covers : (support e side).Covers := by
  intro x
  unfold Frozen.degree
  change Frozen.hit ((Z \ W).image (fun z => .inr (.inl z))) x +
    (∑ p ∈ (touched s t).image realPair, _) +
    (∑ q ∈ univ.image dummyPair, _) = Frozen.hit (view e side).vertices x
  rw [sum_image realPair_inj.injOn, sum_image dummyPair_inj.injOn]
  rcases x with ⟨i,b⟩ | j | ⟨k,c⟩
  · cases b <;> simp [Frozen.hit, realPair, dummyPair, extra, mem_view_real]
  · simp [Frozen.hit, realPair, dummyPair, extra, mem_view_single]
  · have hx := mem_view_dummy e side k c
    unfold extra at hx
    cases c <;> simp [Frozen.hit, realPair, dummyPair, extra, hx]

/-- The mandatory dummy block of an extended rectangular dictionary. -/
def core (B : Vertex n r a → Vertex n r a → F) : Matrix (Fin a) (Fin a) F :=
  Matrix.of fun i j => B (extra (i,side i)) (extra (j,!(side j)))

def correction (B : Vertex n r a → Vertex n r a → F) (x y : Vertex n r a) : F :=
  ∑ j, (∑ i, B x (extra (i,!(side i))) * (core side B)⁻¹ i j) *
    B (extra (j,side j)) y

/-- A single matrix and one fixed mandatory block realize the ordinary
fundamental dictionary on *all* old rows and unused original columns. -/
structure Realizes (h : Completed A s Z) (side : Fin a → Bool)
    (B : Vertex n r a → Vertex n r a → F) : Prop where
  unit : IsUnit (core side B).det
  entry : ∀ (i : Index s Z) (p : Fin n × Bool), p.1 ∉ s →
    B (old i) (.inl p) - correction side B (old i) (.inl p) = fundamental h i p

variable {side : Fin a → Bool} {h : Completed A s Z}
  {B : Vertex n r a → Vertex n r a → F}

theorem Realizes.det_factor (hr : Realizes h side B) :
    ((view e side).minor B).det = (core side B).det * (minor h e).det := by
  let M := (view e side).minor B
  have hc : M.toBlocks₂₂ = core side B := rfl
  let inv : Invertible (core side B) := Matrix.invertibleOfIsUnitDet _ hr.unit
  have schur :
      M.toBlocks₁₁ - M.toBlocks₁₂ * (core side B)⁻¹ * M.toBlocks₂₁ = minor h e := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact hr.entry i.val (name (e j)) (mem_sdiff.mp (e j).1.property).2
  change M.det = _
  calc
    M.det = (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det :=
      congrArg Matrix.det (Matrix.fromBlocks_toBlocks M).symm
    _ = _ := by rw [hc, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, schur]

theorem Realizes.exchange_iff (hr : Realizes h side B) (hw : W ⊆ Z) :
    ((view e side).minor B).det ≠ 0 ↔ Completed A t W := by
  rw [hr.det_factor e, ← minor_iff h e hw]
  simp [hr.unit.ne_zero]

/-- Every shortest gain has an actual nonzero restored minor in this same
extension. The number of selected real pairs counts the symmetric difference. -/
theorem Realizes.shortest (hr : Realizes h side B) (g : Shortest A s t) :
    ∃ W ⊆ Z, ∃ f : ↥(removed s t Z W) ≃ Fresh s t,
      ((view f side).minor B).det ≠ 0 ∧ (support f side).singles.card = 2 ∧
      (support f side).real.card = distance s t := by
  obtain ⟨W,hw,c,sz⟩ := shortest_completed h g
  let f := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr c.2)
  exact ⟨W,hw,f,(hr.exchange_iff f hw).mpr c,(single_count f side).trans sz,real_count f side⟩

/-- Combine the exact named minor, Schur normalization and the frozen
single-crossing theorem. This is valid for a cumulative exchange as well. -/
theorem Realizes.tight_exchange (hr : Realizes h side B) (hw : W ⊆ Z)
    {D : Frozen.Chart (Vertex n r a)} (ha : D.Admissible (support e side))
    (hf : D.Feasible B) {q : ℕ} (hc : (Z \ W).card = 2*q)
    (hd : (distance s t : ℤ) = q * D.d) :
    (((view e side).minor (D.keepTight B)).det ≠ 0 ↔ Completed A t W) ∧
    ∀ σ, (view e side).term B σ ≠ 0 → ∀ H ∈ D.cuts,
      ∃! edge, edge ∈ (view e side).edges σ ∧ Frozen.Cross H edge := by
  have hv : (view e side).vertices = (support e side).vertices := rfl
  have hq := (single_count e side).trans hc
  have len : ((support e side).real.card : ℤ) = q * D.d := by rw [real_count,hd]
  rw [ha.det_keepTight hf hv hq len]
  refine ⟨hr.exchange_iff e hw, fun σ hn H hH => ?_⟩
  exact ((ha.term_equality hf hv hq hn).2.mp len).unique_crossing hH

/-- Zero inserted pairs gives exactly the original chart. -/
def ordinary (h : Completed A s Z) : Vertex n r 0 → Vertex n r 0 → F
  | .inl (i,b), .inl j =>
      if hi : i ∈ s then fundamental h (.inl (⟨i,hi⟩,b)) j else 0
  | .inr (.inl z), .inl j =>
      if hz : z ∈ Z then fundamental h (.inr ⟨z,hz⟩) j else 0
  | _, _ => 0

theorem ordinary_realizes (h : Completed A s Z) :
    Realizes h (fun _ => false) (ordinary h) := by
  constructor
  · rw [Matrix.det_isEmpty]
    exact isUnit_one
  · rintro (⟨⟨i,hi⟩,b⟩ | ⟨j,hj⟩) p _ <;> simp [correction, old, ordinary, *]

end
end UMP.Dictionary
