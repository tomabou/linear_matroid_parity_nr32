import UMP.WallRecoverExpanded

/-! # Read the nonzero terms of a selected physical contact

This implementation avoids evaluating the expensive frozen matrix on
zero coefficients. Only the exit case falls back to scanning a column for
its nonzero coordinates. The number of scalar factors and the cost of
finding the coordinates must be distinguished. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain Matrix
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {k : ℕ}

abbrev Coord (n r N : ℕ) := Node n r N ⊕ Node n r N

section
variable (s Z t j H xs)

def terms : EndsAt xs → Finset (Coord n r N)
  | .inl (.inl e) => {tagged s Z (.inl (e,false))}
  | .inl (.inr C) => if lookupTip s Z t j H ∈ C then ∅ else {tagged s Z (wallBud s Z t j C)}
  | .inr (.inl i) => univ.filter (fun w => (xs.get i).exit.value w ≠ 0)
  | .inr (.inr false) => {tagged s Z (lookupTip s Z t j H)}
  | .inr (.inr true) => ∅

theorem terms_mem (x : EndsAt xs) (z : Coord n r N)
    (nz : rawValue s Z t j H xs x z ≠ 0) : z ∈ terms s Z t j H xs x := by
  rcases x with (e|C)|i|(_|_)
  · exact mem_singleton.mpr (axis_support nz)
  · by_cases inside : lookupTip s Z t j H ∈ C
    · exact (nz (by simp [rawValue,first,entrance,inside])).elim
    · rw [terms,ite_eq_right inside]
      simp only [rawValue,first,entrance,ite_true,ite_eq_right inside] at nz
      exact mem_singleton.mpr (axis_support nz)
  · exact mem_filter.mpr ⟨mem_univ _,nz⟩
  · exact mem_singleton.mpr (axis_support nz)
  · exact (nz rfl).elim

end

theorem terms_size {h : Completed A s Z} (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (x : EndsAt xs) :
    (terms s Z t j H xs x).card ≤ 2 := by
  rcases x with (e|C)|i|(_|_)
  · simp [terms]
  · rw [terms]
    split <;> simp
  · obtain ⟨u,v,cover⟩ := (table_sparse c mh valid (onTable _ (xs.get_mem i))).2
    refine le_trans (card_le_card ?_) (card_le_two (a := u) (b := v))
    intro z m
    exact mem_insert.mpr ((cover _ (mem_filter.mp m).2).imp_right mem_singleton.mpr)
  · simp [terms]
  · simp [terms]

theorem pair_terms {h : Completed A s Z} (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (x y : EndsAt xs) :
    (terms s Z t j H xs x).card * (terms s Z t j H xs y).card ≤ 4 :=
  Nat.mul_le_mul (terms_size c mh valid onTable x) (terms_size c mh valid onTable y)

section
variable (s Z t j H ps xs)

/-- Use the two actual endpoint supports. Neither a probe nor the
contact of two columns of the same internal child is evaluated. -/
def sparseNumeric : ProbeAt xs F :=
  let tip := lookupTip s Z t j H
  let ξ := terms s Z t j H xs
  let v := rawValue s Z t j H xs
  let M := Shell.Border.Cuts.alt (Matrix.of (tightTable s Z t j ps))
  Matrix.of fun x y =>
    if clash tip (collapseKey xs x) (collapseKey xs y) then 0
    else ∑ i ∈ ξ x, v x i * ∑ w ∈ ξ y, M i w * v y w

def ordinaryTable :=
  physical s Z t j H xs (sparseNumeric s Z t j H ps xs)

theorem sparseNumeric_eq (k : ℕ) :
    sparseNumeric s Z t j H ps xs = numeric s Z t j H ps xs k 0 := by
  ext x y
  by_cases nx : x = probe xs
  · subst x
    have zero : numeric s Z t j H ps xs k 0 (probe xs) y = 0 := by
      by_cases ny : y = probe xs
      · rw [ny,numeric_diag]
      · rw [numeric_test _ _ _ _ _ _ _ _ _ _ ny]
        simp
    rw [zero]
    simp [sparseNumeric,probe,terms]
  by_cases ny : y = probe xs
  · subst y
    rw [numeric_skew,numeric_test _ _ _ _ _ _ _ _ _ _ nx]
    simp [sparseNumeric,probe,terms]
  rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ nx ny,sparseNumeric,Matrix.of_apply]
  split
  · rfl
  rw [dotProduct,← sum_subset (subset_univ (terms s Z t j H xs x)) (by
    intro i _ mi
    rw [show rawValue s Z t j H xs x i = 0 from
      Classical.byContradiction fun nz => mi (terms_mem _ _ _ _ _ _ _ _ nz),zero_mul])]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [mulVec,dotProduct]
  apply sum_subset (subset_univ _)
  intro w _ mw
  rw [show rawValue s Z t j H xs y w = 0 from
    Classical.byContradiction fun nz => mw (terms_mem _ _ _ _ _ _ _ _ nz),mul_zero]

theorem ordinaryTable_eq (k : ℕ) :
    ordinaryTable s Z t j H ps xs = expandedTest s Z t j H ps xs k 0 := by
  rw [ordinaryTable,sparseNumeric_eq _ _ _ _ _ _ _ k]
  rfl

def sparsePath (k : ℕ) :=
  Probe.Packed.walk (ordinaryTable s Z t j H ps xs) (recoveryGrade s Z t j H k xs)
    (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H+k)
    (recoveryVector s Z t j H k xs)

theorem sparsePath_eq (k : ℕ) :
    sparsePath s Z t j H ps xs k = runPath s Z t j H ps xs k := by
  rw [sparsePath,ordinaryTable_eq _ _ _ _ _ _ _ k]
  rfl

end
end UMP.HI.PhaseLink.Reduced.Static.Join
