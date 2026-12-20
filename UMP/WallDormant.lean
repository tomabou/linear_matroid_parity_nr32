import UMP.WallDormantIndex
import UMP.WallDormantDet

/-! # Removing every ordinary zero-length child of an internal wall

In the common table the empty record is an unscaled tip axis. Its only
possible ordinary neighbour is its direct bud. The test does not see the
axis even when it has the requested grade. All other child columns may
be arbitrary cached representatives of their own real supports. The
factor removed from the determinant is independent of the functional
and the requested grade.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Dormant

open Dictionary Config Cover Finset Augment Peel Reverse Sum Matrix Face.Stair
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F}

def weight (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (P : UMP.Selection n) (i : D s Z t j H P) : F :=
  fixedForm s Z t j ps (tagged s Z (lookupTip s Z t j i.val.val))
    (tagged s Z (Records.wallBud s Z t j i.val.val))

theorem weight_ne (c : Contacts h t j ps) (i : D s Z t j H P) :
    weight s Z t j ps H P i ≠ 0 := by
  have sp := Records.split_read c (kid_data i.val).1
  have ne := c.src.tagged_contact (c.src.own sp.1)
  exact ne

theorem factor_ne (c : Contacts h t j ps) (H : Wall n r N) (P : UMP.Selection n) :
    ∏ i, weight s Z t j ps H P i ^ 2 ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (weight_ne c i))

theorem tip_column (canonical : Canonical s Z t j H prev P) (i : D s Z t j H P) :
    cachedColumn s Z t j H prev (canonical.record i.val) =
      Pi.single (tagged s Z (lookupTip s Z t j i.val.val)) 1 := by
  rw [canonical.cached_eq,i.property.2,card_empty]
  rfl

theorem cached_inside (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (i : ↥(wallKids s Z t j H)) {x}
    (nz : cachedColumn s Z t j H prev (canonical.record i) x ≠ 0) :
    Sum.elim id id x ∈ i.val := by
  have sub : localSupport P i.val ⊆ localSupport univ i.val :=
    filter_subset_filter _ (subset_univ _)
  obtain ⟨u,eq⟩ := (valid _ (c.child_parent cut i)).vector c (kid_data i).1
    (card_le_card sub) (canonical i)
  rw [canonical.cached_eq,eq,Pi.smul_apply,smul_eq_mul] at nz
  exact Named.read_name (right_ne_zero_of_mul nz)

theorem forced_weight (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : ℕ) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) (i : D s Z t j H P) :
    commonTable s Z t j H prev ps m β (canonical.locate (inl i.val))
      (canonical.locate (budAt c cut i)) = weight s Z t j ps H P i := by
  let z := (⟨_,bud_direct c cut i.val i.property.1⟩ : ↥(directSites s Z t j H))
  have eq := commonTable_contact s Z t j H prev ps m β (inl (canonical.record i.val)) (inr z)
  simp only [bodyVector,Sum.elim_inl,Sum.elim_inr,tip_column canonical i,single_dotProduct,
    one_mul,mulVec_single_one] at eq
  exact eq

theorem forced_zero (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (m : ℕ) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (i : D s Z t j H P) (v : Residual s Z t j H P) (ne : v ≠ budAt c cut i) :
    commonTable s Z t j H prev ps m β (canonical.locate (inl i.val))
      (canonical.locate v) = 0 := by
  have par := Records.split_read c cut
  have ch := (c.src.wallKids_child cut).mp i.val.property
  have sp := Records.split_read c ch.1
  have diff := mt (c.reduced_external_buds.inherited_iff cut ch par sp).1.mp i.property.1
  obtain ⟨_,direct,_,only,hide⟩ := ordinary_anchor c cut par ch sp diff
  let a := lookupTip s Z t j i.val.val
  let b := Records.wallBud s Z t j i.val.val
  have outside (y : Node n r N ⊕ Node n r N) (out : Sum.elim id id y ∉ i.val.val)
      (nz : fixedForm s Z t j ps (tagged s Z a) y ≠ 0) : Sum.elim id id y = b := by
    have adj := slot_contact nz
    rw [tag_name] at adj
    exact (only _ out).mp adj
  rcases v with k|(_|z)
  · by_cases same : k = i.val
    · subst k
      rw [commonTable,Wall.entry]
      exact Named.both_alt _ _ _ _
    have eq := commonTable_contact s Z t j H prev ps m β (inl (canonical.record i.val))
      (inl (canonical.record k))
    simp only [bodyVector,Sum.elim_inl,tip_column canonical i,single_dotProduct,one_mul] at eq
    refine eq.trans ?_
    change (fixedForm s Z t j ps *ᵥ cachedColumn s Z t j H prev (canonical.record k))
        (tagged s Z a) = 0
    apply sum_eq_zero
    intro y _
    by_contra nz
    have inside := cached_inside canonical c cut valid k (right_ne_zero_of_mul nz)
    have out := disjoint_left.mp (c.src.kid_disjoint k i.val same) inside
    have e := outside y out (left_ne_zero_of_mul nz)
    have mb : b ∈ k.val := e ▸ inside
    exact direct _ ((c.src.wallKids_child cut).mp k.property) mb
  · have eq := commonTable_test_col s Z t j H prev ps m β (inl (canonical.record i.val))
    simp only [bodyVector,Sum.elim_inl,tip_column canonical i] at eq
    refine eq.trans ?_
    have hidden : stageMask s Z t j H m a = false := by
      change visibleLocal s Z t j H a = false at hide
      simp [stageMask,hide]
    have zero : Named.maskedVector (stageMask s Z t j H m)
        (Pi.single (tagged s Z a) (1 : F)) = 0 := by
      funext y
      by_cases q : y = tagged s Z a
      · subst y; simp [Named.maskedVector,tag_name,hidden]
      · simp [Named.maskedVector,q]
    exact (congrArg β zero).trans (map_zero β)
  · have eq := commonTable_contact s Z t j H prev ps m β (inl (canonical.record i.val))
      (inr (directSite z))
    simp only [bodyVector,Sum.elim_inl,Sum.elim_inr,tip_column canonical i,single_dotProduct,
      one_mul,mulVec_single_one] at eq
    refine eq.trans ?_
    change fixedForm s Z t j ps (tagged s Z a) (tagged s Z z.val) = 0
    by_contra nz
    have out : Sum.elim id id (tagged s Z z.val) ∉ i.val.val := by
      rw [tag_name]
      exact (mem_filter.mp z.property).2 i.val
    have e := outside _ out nz
    rw [tag_name] at e
    exact ne (congrArg inr (congrArg some (Subtype.ext e)))

theorem remove_idle_det (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (m : ℕ) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    ((commonTable s Z t j H prev ps m β).submatrix canonical.locate canonical.locate).det =
      (∏ i, weight s Z t j ps H P i ^ 2) *
        ((commonTable s Z t j H prev ps m β).submatrix
          (canonical.locate ∘ (Subtype.val : K s Z t j H P → _))
          (canonical.locate ∘ (Subtype.val : K s Z t j H P → _))).det := by
  let M := (commonTable s Z t j H prev ps m β).submatrix canonical.locate canonical.locate
  have skew (x y) : M x y = -M y x := by
    simp only [M,submatrix_apply,commonTable,Wall.entry]
    exact eq_neg_of_add_eq_zero_left ((Named.both_alt _ _ _).swap _ _)
  have det := Shell.Border.dormant_det M skew (layout (P := P) c cut)
    (forced_zero canonical c cut valid m β)
  refine det.trans (congrArg (· * _) ?_)
  exact prod_congr rfl (fun i _ => congrArg (· ^ 2) (forced_weight canonical c cut m β i))

theorem remove_idle (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (m : ℕ) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    ((commonTable s Z t j H prev ps m β).submatrix canonical.locate canonical.locate).det ≠ 0 ↔
      ((commonTable s Z t j H prev ps m β).submatrix
        (canonical.locate ∘ (Subtype.val : K s Z t j H P → _))
        (canonical.locate ∘ (Subtype.val : K s Z t j H P → _))).det ≠ 0 := by
  rw [remove_idle_det canonical c cut valid,mul_ne_zero_iff,and_iff_right (factor_ne c H P)]

end UMP.HI.PhaseLink.Reduced.Static.Dormant
