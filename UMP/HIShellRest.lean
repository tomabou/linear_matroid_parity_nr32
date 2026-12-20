import UMP.HIShellPrinted
import UMP.HIShellGroupPull

/-! # Remove every idle maximal cut and its private bud in one permutation -/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Sum Matrix
open Face.Stair Face.Stair.Wires
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j a : ℕ} {s v Q : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
    {S : Support (Node n r N)}

variable {D : Finset (Fin r)}

theorem idle_empty (c : Contacts h t j ps) (i : Idle (counts s Z t j Q)) :
    localSupport Q i.val.val = ∅ := by
  have eq : Face.Stair.part (groupOf s Z t j) Q (inl i.val) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_not_pos i.property)
  rw [c.src.group_part] at eq
  exact eq

theorem Contacts.idle_axis (c : Contacts h t j ps) (i : Idle (counts s Z t j Q)) :
    ∃ p ∈ keptPairs s Z t j, p.1 ∈ i.val.val ∧ p.2 ∉ i.val.val ∧ ∃ u : Fˣ,
      (sheets c Q D).col (inl i.val) = (u : F) • Pi.single (tagged s Z p.1) 1 := by
  obtain ⟨e,m,l,r,u,eq⟩ := c.local_empty i.val
  refine ⟨e,m,l,r,u,?_⟩
  change localColumn s Z t j ps i.val.val (localSupport Q i.val.val) = _
  rw [idle_empty c i]
  exact eq

theorem Contacts.sheets_inside (c : Contacts h t j ps) (k : ↥(maxima s Z t j))
    {y} (nz : sheets c Q D y (inl k) ≠ 0) : Sum.elim id id y ∈ k.val := by
  obtain ⟨z,m,eq,_⟩ := localColumn_support
    (show localColumn s Z t j ps k.val (localSupport Q k.val) y ≠ 0 from nz)
  rw [eq,tag_slot]
  exact (mem_inter.mp (mem_filter.mp m).1).2

theorem Contacts.idle_own (c : Contacts h t j ps) (i : Idle (counts s Z t j Q)) :
    raw c Q D (inl i.val) (inr (inl i.val)) ≠ 0 := by
  obtain ⟨p,m,l,r,u,eq⟩ := c.idle_axis (D := D) i
  have a (z) : sheets c Q D z (inl i.val) =
      (u : F) * (Pi.single (tagged s Z p.1) 1 : _ → F) z := congrFun eq z
  have b (z) : sheets c Q D z (inr (inl i.val)) =
      (Pi.single (tagged s Z p.2) 1 : _ → F) z := by
    rw [← bud_pair c i.val m l r]
    rfl
  simpa [raw,mul_apply,a,b,Pi.single_apply] using
    (mul_ne_zero u.ne_zero (c.src.tagged_contact (c.src.own m)))

theorem Contacts.idle_zero (c : Contacts h t j ps) (sub : D ⊆ Z)
    (i : Idle (counts s Z t j Q)) (k : Positions s Z t j Q D)
    (ne : k ≠ inr (inl i.val)) : raw c Q D (inl i.val) k = 0 := by
  obtain ⟨p,m,l,r,u,eq⟩ := c.idle_axis (D := D) i
  by_contra nz
  simp only [raw,mul_apply,transpose_apply] at nz
  obtain ⟨y,_,e⟩ := exists_ne_zero_of_sum_ne_zero nz
  have sy := right_ne_zero_of_mul e
  obtain ⟨x,_,q⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul e)
  have sx := left_ne_zero_of_mul q
  have edge := right_ne_zero_of_mul q
  have ex : x = tagged s Z p.1 := by
    by_contra n
    change (sheets c Q D).col (inl i.val) x ≠ 0 at sx
    rw [eq] at sx; simp [n] at sx
  subst x
  have xy := slot_contact edge
  rw [tag_name] at xy
  have hy : Sum.elim id id y ∉ i.val.val := by
    intro inside
    rcases k with k|w
    · have same : k = i.val := by_contra fun diff =>
        disjoint_left.mp (c.src.disjoint s k i.val diff) (c.sheets_inside k sy) inside
      subst k
      have ey : y = tagged s Z p.1 := by
        by_contra n
        change (sheets c Q D).col (inl i.val) y ≠ 0 at sy
        rw [eq] at sy; simp [n] at sy
      subst y
      have := fixed_side s Z t j ps _ _ edge
      omega
    · have ey : y = tagged s Z (outsideName c Q D w) := by
        by_contra n
        exact sy (by simp [sheets,n])
      rw [ey,tag_name] at inside
      exact outside_clear c sub w i.val inside
  have tgt := (c.tight.exact (c.src.own m) (mem_filter.mp i.val.property).1 m l hy).mp xy
  rcases k with k|w
  · exact outside_clear (Q := Q) c sub (inl i.val) k (by
      change bud c (inl i.val) ∈ k.val
      rw [bud_pair c i.val m l r,← tgt]
      exact c.sheets_inside k sy)
  · have ey : y = tagged s Z (outsideName c Q D w) := by
      by_contra n
      exact sy (by simp [sheets,n])
    rw [ey,tag_name] at tgt
    exact ne (congrArg inr (name_inj c Q D (tgt.trans (bud_pair c i.val m l r).symm)))

noncomputable def survivorIndex (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (Q : UMP.Selection n) (D : Finset (Fin r)) :=
  (wire (counts s Z t j Q) ↥D) ∘ Shell.Border.active

theorem Contacts.remove_idle (c : Contacts h t j ps) (sub : D ⊆ Z) (Q : UMP.Selection n) :
    let w := survivorIndex s Z t j Q D
    (raw c Q D).det ≠ 0 ↔ ((raw c Q D).submatrix w w).det ≠ 0 := by
  intro w
  exact (Shell.Border.dormant_reindex _ (raw_skew c Q D)
    (wire (counts s Z t j Q) ↥D) (c.idle_zero sub)).trans
    (and_iff_right (fun i => c.idle_own i))

end UMP.HI.PhaseLink.Reduced
