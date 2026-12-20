import UMP.WallRecoverPacked
import UMP.WallRecoverOnList
import UMP.WallRecoverSparse
import UMP.WallExpandForm
import UMP.WallTight

/-! # Executable recovery on a selected list at a logged hit

All tests use the same scan. For the compact version, the index is built
once from the selected slots. The event counter includes failed searches
and ordered pairs. No bound on numerical coefficient evaluation is used.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {k : ℕ}

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ} {z : Node n r N ⊕ Node n r N → F}


section
variable (s Z t j H ps xs k)

def runPath :=
  Probe.Packed.walk (expandedTest s Z t j H ps xs k 0) (recoveryGrade s Z t j H k xs)
    (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H+k)
    (recoveryVector s Z t j H k xs)

end

section
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)

include h good bound hit mh valid

theorem recoverList_mem (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) :
    z ∈ recoverList s Z t j H (ds.map Step2.pivot) xs k ↔
      recovery s Z t j H (ds.map Step2.pivot) xs k z :=
  Probe.scan_iff (expandedTest_complementary h good bound hit mh valid onTable k 0)
    (Nat.le_add_right _ _) (recovery_layout h good bound hit mh valid onTable cap).cap z


theorem runPath_spec (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (num : xs.length = k) :
    let run := runPath s Z t j H (ds.map Step2.pivot) xs k
    run.1 = recoverList s Z t j H (ds.map Step2.pivot) xs k ∧
    run.1.length ≤ (if beginAt s Z t j H+k ≤ t.tick H then 2 else 8) ∧
    run.2 ≤ 16*k+12 := by
  intro run
  have L := recovery_layout h good bound hit mh valid onTable cap
  have tight := expandedTest_complementary h good bound hit mh valid onTable k 0
  have len : beginAt s Z t j H+k = beginAt s Z t j H+xs.length := by rw [num]
  obtain ⟨eq,paid⟩ := Probe.Packed.walk_spec
    (v := recoveryVector s Z t j H k xs) L len tight
  change run.1 = _ at eq
  rw [eq]
  exact ⟨rfl,Probe.scan_bound L len tight,paid.trans_eq (by rw [num])⟩

theorem recoverList_det (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (num : xs.length = k)
    (β : Test n r N F) :
    (∃ z ∈ recoverList s Z t j H (ds.map Step2.pivot) xs k, β z ≠ 0) ↔
      (expandedTest s Z t j H (ds.map Step2.pivot) xs k β).det ≠ 0 := by
  have c := scheduleLog_contacts h good bound hit
  have L := recovery_layout h good bound hit mh valid onTable cap
  have tight := expandedTest_complementary h good bound hit mh valid onTable k
  have len : beginAt s Z t j H+k = beginAt s Z t j H+xs.length := by rw [num]
  exact Probe.scan_iff_det L len (tight 0) (tight β)
    (expanded_skew s Z t j H _ xs k β) (expanded_same s Z t j H _ xs k 0 k β)
    (fun i _ => expanded_row c mh onTable k β i)

end

end UMP.HI.PhaseLink.Reduced.Static.Join
