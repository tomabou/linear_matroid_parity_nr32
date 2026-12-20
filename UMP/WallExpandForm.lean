import UMP.WallExpandRaw
import UMP.WallJoinMatrix
import UMP.WallRecoverNames

/-! # The physical test reads exactly the masked record vectors

Skew symmetry, alternation and the independence of the ordinary entries
hold for every list. On actual records the signed test row reads the
masked vector of each physical endpoint, including private entrances
and placeholder exits. The list need not pass a prefix check.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix Face.Stair
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

abbrev Place {F : Type} {n r N : ℕ} (xs : List (Records.Pair n r N F)) :=
  V (Fin xs.length) Bool

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {j : ℕ} {H : Wall n r N}
    {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}

section
variable (s Z t j H ps xs) (k : ℕ) (β : Test n r N F)

theorem expanded_skew (x y : Place xs) :
    expandedTest s Z t j H ps xs k β x y =
      -expandedTest s Z t j H ps xs k β y x :=
  physical_skew s Z t j H xs _ (numeric_skew _ _ _ _ _ _ _ _ _) x y

theorem expanded_diag (x : Place xs) :
    expandedTest s Z t j H ps xs k β x x = 0 :=
  physical_diag s Z t j H xs _ (numeric_diag _ _ _ _ _ _ _ _ _) x

theorem expanded_alt : Alt (expandedTest s Z t j H ps xs k β) :=
  physical_alt s Z t j H xs _ (numeric_skew _ _ _ _ _ _ _ _ _)
    (numeric_diag _ _ _ _ _ _ _ _ _)

theorem expanded_same (k' : ℕ) (γ : Test n r N F) (x : Place xs) (nx : x ≠ Probe.test _)
    (y : Place xs) (ny : y ≠ Probe.test _) :
    expandedTest s Z t j H ps xs k β x y =
      expandedTest s Z t j H ps xs k' γ x y := by
  apply physical_same _ _ _ _ _ _ _ _ _ _ nx _ ny
  intro u nu v nv
  rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ nu nv,
    numeric_contact _ _ _ _ _ _ _ _ _ _ _ nu nv]

private theorem numeric_test_all (x : EndsAt xs) :
    numeric s Z t j H ps xs k β (probe xs) x =
      -β (Named.maskedVector (stageMask s Z t j H k) (rawValue s Z t j H xs x)) := by
  by_cases eq : x = probe xs
  · subst x
    have zero : Named.maskedVector (stageMask s Z t j H k)
        (rawValue s Z t j H xs (probe xs)) = 0 := by
      funext i
      simp [Named.maskedVector,rawValue,probe]
    rw [numeric_diag,zero,map_zero,neg_zero]
  exact numeric_test _ _ _ _ _ _ _ _ _ _ eq

end

/-- Values read from physical ports, with no numerical contribution
from a pinned entrance, whether at the first or any later step. -/
theorem column_project (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (x : Place xs) :
    recoveryColumn s Z t j H xs x =
      if later (step xs) x || pin s Z t j H xs (Shell.Chain.project (owner xs) x)
      then 0 else rawValue s Z t j H xs (Shell.Chain.project (owner xs) x) := by
  rcases x with i|i|(_|_)
  · have m := onTable _ (xs.get_mem i)
    change (xs.get i).enter.value =
      if decide ((xs.get i).index - 1 ≠ 0) || pin s Z t j H xs (.inl (xs.get i).owner)
      then 0 else (first s Z t j H (xs.get i).owner).value
    rcases (mem_table c mh).mp m with ⟨_,_,eq⟩|⟨C,_,a,_,ma,eq⟩
    · rw [← eq]
      rfl
    · rw [← eq]
      have pos := (mem_ladder.mp ma).1
      by_cases one : a = 1
      · subst a
        by_cases tip : lookupTip s Z t j H ∈ C <;>
          simp [Records.materialize,pin,tip,first,entrance]
      · have laterStage : a - 1 ≠ 0 := by omega
        simp [Records.materialize,laterStage,entrance,one]
  · rfl
  · rfl
  · rfl

theorem expanded_row (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (k : ℕ) (β : Test n r N F)
    (x : Place xs) :
    expandedTest s Z t j H ps xs k β (Probe.test _) x =
      -β (recoveryVector s Z t j H k xs x) := by
  rw [expandedTest,physical_row,recoveryVector,column_project c mh onTable]
  split
  · have zero : Named.maskedVector (F := F) (stageMask s Z t j H k) 0 = 0 := by
      funext i
      simp [Named.maskedVector]
    rw [zero,map_zero,neg_zero]
  · exact numeric_test_all _ _ _ _ _ _ _ _ _ _

end UMP.HI.PhaseLink.Reduced.Static.Join
