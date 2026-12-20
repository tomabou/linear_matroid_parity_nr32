import UMP.HIShellGroupGrade
import UMP.HIShellOutside

/-!
# The root grade mask is invisible on actual surviving ports

A common positive cut is possible only for coordinates of the same
exit. All terms on such a diagonal vanish by the side test. In particular
no assumption on the global determinant is used.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

open Face.Stair Face.Stair.Wires Matrix Sum

variable {D : Finset (Fin r)} {Q : UMP.Selection n}

/-- Unfiltered numerical argument at a surviving boundary slot. -/
noncomputable def liveSite (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N)))
    (Q : UMP.Selection n) (D : Finset (Fin r)) (i : Opened (counts s Z t j Q) ↥D) :=
  site (groupColumn s Z t j ps) (groupOf s Z t j) (counts s Z t j Q) D Q
    (Dormant.port _ D i)

noncomputable def liveArgument (c : Contacts h t j ps)
    (Q : UMP.Selection n) (D : Finset (Fin r)) (i : Opened (counts s Z t j Q) ↥D) :=
  Face.Stair.Layout.argument (ports c).bud (ports c).src (liveSite s Z t j ps Q D i)

theorem Contacts.live_allowed (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (sub : D ⊆ Z) (i : Opened (counts s Z t j Q) ↥D) {z}
    (nz : liveArgument c Q D i z ≠ 0) :
    (ports c).allowed (liveSite s Z t j ps Q D i) z := by
  rcases i with i|i|q
  · exact bud_allowed c levels i.val nz
  · exact exit_allowed c levels i.val
      (show Face.Stair.part (groupOf s Z t j) Q i.val ⊆ _ from inter_subset_right)
      i.property nz
  · exact root_allowed c (sub q.property) nz

theorem Contacts.live_inside (c : Contacts h t j ps)
    (sub : D ⊆ Z) (i : Opened (counts s Z t j Q) ↥D) {z}
    (nz : liveArgument c Q D i z ≠ 0)
    (p : ↥(maxima s Z t j)) (mem : Sum.elim id id z ∈ p.val) :
    ∃ q : Dormant.Live (counts s Z t j Q), i = .inr (.inl q) ∧ q.val = .inl p := by
  have mp := (mem_filter.mp p.property).1
  rcases i with i|i|q
  · change (ports c).bud i.val z ≠ 0 at nz
    have eq : z = tagged s Z (bud c i.val) := by
      by_contra ne
      exact nz (by simp [ports,ne])
    have er : Sum.elim id id z = bud c i.val := by
      rw [eq,tagged,Named.tag]
      split <;> rfl
    exact (bud_outside c i.val mp (er ▸ mem)).elim
  · change groupColumn s Z t j ps i.val (Face.Stair.part (groupOf s Z t j) Q i.val) z ≠ 0 at nz
    refine ⟨i,rfl,?_⟩
    rcases i with ⟨k|e,m⟩
    · obtain ⟨x,hx,eq,_⟩ := localColumn_support
        (show localColumn s Z t j ps k.val
          (Face.Stair.part (groupOf s Z t j) Q (.inl k)) z ≠ 0 from nz)
      have er : Sum.elim id id z = x := by
        rw [eq,Named.tag]
        split <;> rfl
      exact congrArg inl (show k = p from by_contra fun ne =>
        disjoint_left.mp (c.src.disjoint s k p ne)
          (mem_inter.mp (mem_filter.mp hx).1).2 (er ▸ mem))
    · have eq : z = Named.tag (decide (e.val ∈ s)) (Sum.inl (e.val,true) : Node n r N) := by
        by_contra ne
        exact nz (by simp [groupColumn,ne])
      have er : Sum.elim id id z = Sum.inl (e.val,true) := by
        rw [eq,Named.tag]
        split <;> rfl
      exact (e.property p ((c.src.real_complete mp _ true).mp (er ▸ mem))).elim
  · change (ports c).src q.val z ≠ 0 at nz
    have eq : z = .inl (unitRow n N q.val) := by
      by_contra ne
      exact nz (by simp [ports,ne])
    subst z
    exact (c.src.singleton_outside mp q.val (sub q.property) mem).elim

theorem fixed_side (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :
    Shell.Chain.Complementary 1 slotSide (fixedForm s Z t j ps) := by
  intro u v nz
  cases u <;> cases v <;> simp [fixedForm,Direct.skew,slotSide] at nz ⊢

theorem Contacts.live_unchanged (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (sub : D ⊆ Z) (i k : Opened (counts s Z t j Q) ↥D) {u v}
    (x : liveArgument c Q D i u ≠ 0) (y : liveArgument c Q D k v ≠ 0) :
    gradedForm s Z t j ps u v = fixedForm s Z t j ps u v := by
  by_cases z : fixedForm s Z t j ps u v = 0
  · simp [gradedForm,z]
  apply levels.unchanged
  intro H m a b
  obtain ⟨K,mK,top,hk⟩ := ExternalBuds.top_over m
  let p : ↥(maxima s Z t j) := ⟨K,mem_filter.mpr ⟨mK,top⟩⟩
  obtain ⟨q,rfl,hq⟩ := c.live_inside sub i x p (hk a)
  obtain ⟨w,rfl,hw⟩ := c.live_inside sub k y p (hk b)
  have e : q = w := Subtype.ext (hq.trans hw.symm)
  subst w
  have same : slotSide u = slotSide v := (c.live_allowed levels sub _ x).2.trans
    (c.live_allowed levels sub _ y).2.symm
  have := fixed_side s Z t j ps u v z
  omega

theorem Contacts.pull_actual (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (Q : UMP.Selection n) {D : Finset (Fin r)} (sub : D ⊆ Z)
    (W : Matrix (Node n r N ⊕ Node n r N) (Opened (counts s Z t j Q) ↥D) F)
    (eq : ∀ i, W.col i = liveArgument c Q D i) :
    (Face.Stair.boundary ((ports c).matrix (gradedForm s Z t j ps)) (groupColumn s Z t j ps)
      (groupOf s Z t j) (counts s Z t j Q) D Q).submatrix
        (Dormant.port _ D) (Dormant.port _ D) = Wᵀ * fixedForm s Z t j ps * W := by
  have role (i) (u) (m : W u i ≠ 0) : liveArgument c Q D i u ≠ 0 := by
    rw [← eq]
    exact m
  change ((ports c).matrix (gradedForm s Z t j ps)).submatrix
      (liveSite s Z t j ps Q D) (liveSite s Z t j ps Q D) = _
  rw [(ports c).pull _ _ W eq (fun i u m => c.live_allowed levels sub i (role i u m))]
  ext i k
  simp only [Matrix.mul_apply,transpose_apply,sum_mul]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  by_cases x : W u i = 0
  · simp [x]
  by_cases y : W v k = 0
  · simp [y]
  rw [c.live_unchanged levels sub i k (role i u x) (role k v y)]

end UMP.HI.PhaseLink.Reduced
