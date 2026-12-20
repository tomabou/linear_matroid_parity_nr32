import UMP.ThreePanelMatrix
import UMP.ThreePanelStep

/-!
# From a principal minor of the residual to a genuine change of labels

The determinant is evaluated on the cumulative support. In particular
injectivity follows from the nonsingular trial, including disjointness
from every old label. Conversely any uncancelled exchange gives a
permutation of the combined support.
-/
namespace UMP.Dictionary.Three.Batch
open Matrix Finset Sum Augment HI.Reverse HI.Face.Stair.Direct Shell.Chain
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a : ℕ}
  {s t : Selection n} {Z W : Finset (Fin r)} {A : PairMatrix F r n}
  {i : ↥s} {j k : New s} {x y : ↥Z}

abbrev named (s t : Selection n) (Z W : Finset (Fin r)) :=
  key (s := s) (t := t) (Z := Z) (W := W)

variable (q : Fin n → Bool × F)

theorem Free.order (f : Free t W i j k x y) (sub : W ⊆ Z) :
    ∃ e : Both s t Z W ⊕ (Fin 2 × Fin 4) ≃ Both s (change t i j k) Z (drop W x y),
      Sum.elim (named s t Z W) (nodes q i j k x y) =
        named s (change t i j k) Z (drop W x y) ∘ e := by
  let u := named s t Z W
  let v := nodes q i j k x y
  let w := named s (change t i j k) Z (drop W x y)
  have dis (a b) : u a ≠ v b := by
    intro e
    have p := (key_range (s := s) (t := t) (Z := Z) (W := W) (v b)).mp ⟨a,e⟩
    have d := (nodes_range q i j k x y (v b)).mp ⟨b,rfl⟩
    cases ev : v b with
    | inl z =>
      rw [ev] at p d
      exact disjoint_left.mp f.real.2 p d
    | inr z =>
      rw [ev] at p d
      exact disjoint_left.mp (f.units sub).2 p d
  have inj : Function.Injective (Sum.elim u v) := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (key_inj e)
    · exact False.elim (dis a b e)
    · exact False.elim (dis b a e.symm)
    · exact congrArg Sum.inr (nodes_inj q i f.jk f.xy e)
  have eq : Set.range (Sum.elim u v) = Set.range w := by
    ext z
    have union : z ∈ Set.range (Sum.elim u v) ↔ z ∈ Set.range u ∨ z ∈ Set.range v := by
      constructor
      · rintro ⟨a|b,e⟩
        · exact Or.inl ⟨a,e⟩
        · exact Or.inr ⟨b,e⟩
      · rintro (⟨a,e⟩|⟨b,e⟩)
        · exact ⟨inl a,e⟩
        · exact ⟨inr b,e⟩
    rw [union]
    unfold w v u named
    rw [key_range,key_range,nodes_range]
    cases z <;> simp only [Sum.elim_inl,Sum.elim_inr,f.real.1,(f.units sub).1,mem_union]
  let a := Equiv.ofInjective _ inj
  let b := Equiv.ofInjective w key_inj
  let p := Equiv.subtypeEquivRight (fun z => Set.ext_iff.mp eq z)
  refine ⟨(a.trans p).trans b.symm,?_⟩
  funext z
  exact (congrArg Subtype.val (b.apply_symm_apply (p (a z)))).symm

omit [Field F] [DecidableEq F] in
theorem free_of_inj (inj : Function.Injective (Sum.elim (named s t Z W) (nodes q i j k x y)))
    (left : x.val ∈ W) (right : y.val ∈ W) (xy : x ≠ y) : Free t W i j k x y := by
  have unused (p : Fin n) (m : p ∈ ({i.val,j.val,k.val} : Selection n)) : p ∉ s ∆ t := by
    intro bad
    obtain ⟨u,e⟩ := (key_range (s := s) (t := t) (Z := Z) (W := W) (inl (p,false))).mpr bad
    obtain ⟨v,d⟩ := (nodes_range q i j k x y (inl (p,false))).mpr m
    have h : (inl u : Both s t Z W ⊕ (Fin 2 × Fin 4)) = inr v := inj (e.trans d.symm)
    cases h
  refine ⟨?_,?_,?_,?_,left,right,xy⟩
  · by_contra bad
    exact unused i.val (by simp) (mem_union_left _ (mem_sdiff.mpr ⟨i.property,bad⟩))
  · intro bad
    exact unused j.val (by simp) (mem_union_right _ (mem_sdiff.mpr ⟨bad,(mem_sdiff.mp j.property).2⟩))
  · intro bad
    exact unused k.val (by simp) (mem_union_right _ (mem_sdiff.mpr ⟨bad,(mem_sdiff.mp k.property).2⟩))
  · intro eq
    subst k
    have e : (inr (0,1) : Both s t Z W ⊕ (Fin 2 × Fin 4)) = inr (1,1) := inj rfl
    exact (by decide : ((0,1) : Fin 2 × Fin 4) ≠ (1,1)) (Sum.inr.inj e)

noncomputable def reduced (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) :=
  Shell.Chain.residual (chartMatrix h) (named s t Z W)

theorem reduced_start (h : Completed A s Z) : reduced h s Z = chartMatrix h := by
  have : IsEmpty (Both s s Z Z) := ⟨by
    intro a
    have bad := (key_range (s := s) (t := s) (Z := Z) (W := Z) (key a)).mp ⟨a,rfl⟩
    cases e : key a <;> simp [e] at bad⟩
  ext i j
  simp [reduced,Shell.Chain.residual,Matrix.mul_apply]

omit [DecidableEq F] in
private theorem det_permute {I R S U : Type} [Fintype I] [Fintype R] [Fintype S]
    [DecidableEq I] [DecidableEq R] [DecidableEq S]
    (M : Matrix U U F) (i : I → U) (j : R → U) (a : S → U)
    (e : I ⊕ R ≃ S) (he : Sum.elim i j = a ∘ e) (hi : (M.submatrix i i).det ≠ 0) :
    (M.submatrix a a).det =
      (M.submatrix i i).det * ((Shell.Chain.residual M i).submatrix j j).det := by
  rw [← det_union _ _ _ hi,he,← Matrix.submatrix_submatrix,Matrix.det_submatrix_equiv_self]

theorem Free.equal_det (f : Free t W i j k x y) (sub : W ⊆ Z)
    (h : Completed A s Z) (nz : ((chartMatrix h).submatrix (named s t Z W) key).det ≠ 0) :
    ((chartMatrix h).submatrix (named s (change t i j k) Z (drop W x y)) key).det =
      ((chartMatrix h).submatrix (named s t Z W) key).det *
      ((reduced h t W).submatrix (nodes (pick h) i j k x y) (nodes (pick h) i j k x y)).det := by
  obtain ⟨e,he⟩ := f.order (pick h) sub
  exact det_permute _ _ _ _ e he nz

end UMP.Dictionary.Three.Batch
