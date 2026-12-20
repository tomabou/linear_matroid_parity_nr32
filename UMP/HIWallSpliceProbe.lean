import UMP.HIWallRebuild
import UMP.HIWallOutside
import UMP.HIWallSplice
import UMP.HIWallBalance

/-! # A fixed collection of real child records can be decoded before testing

The original support may have a different set of internal names. Only
the exterior addresses, the parent bit and its eligibility test survive.
The construction preserves zeros, not merely a selected matching.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open UMP.Shell.Border
namespace Static
variable {prev : Cache n r N F}
    {Q : ↥(wallKids s Z t j H) → UMP.Selection n}

def Listed (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (P : UMP.Selection n)
    (Q : ↥(wallKids s Z t j H) → UMP.Selection n) :=
  ∀ i, Q i ⊆ localSupport univ i.val ∧ (localSupport P i.val).card = (Q i).card ∧
    Q i ∈ atLength (prev i.val) (Q i).card

theorem below_counts (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (original : BelowOK s Z t j H P) (sel : Listed s Z t j H prev P Q) :
    (P ∩ s).card = (splice P Q ∩ s).card := by
  apply c.src.splice_inter (fun i => (sel i).1)
  intro i
  have nz := valid.alive c cut i (Q i) (sel i).1 (sel i).2.2
  exact c.same_count (kid_data i).1 (filter_subset_filter _ (subset_univ _))
    (sel i).1 (sel i).2.1 (original.child c.src i) (Named.read_balance _ _ _ _ _ _ nz).1

set_option maxHeartbeats 800000 in
theorem splice_probe (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (sub : P ⊆ localSupport univ H)
    (original : BelowOK s Z t j H P) (sel : Listed s Z t j H prev P Q)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    FixedProbe s Z t j ps H prev P Q β ↔ β (wallColumn s Z t j ps H (splice P Q)) ≠ 0 := by
  have inc := fun i => (sel i).1
  have sub' := splice_sub sub inc
  have size := c.src.splice_card inc (fun i => (sel i).2.1)
  have side := below_counts c cut valid original sel
  have eq := c.same_gate cut sub sub' size side
  have bal := c.same_balance cut sub sub' size side
  rw [← fixed_iff c cut valid (c.src.splice_local P inc) (fun i => (sel i).2.2)]
  let sh := fun z => (gate s Z t j (s ∆ P) H).eligible z && visibleLocal s Z t j H z
  let sh' := fun z => (gate s Z t j (s ∆ splice P Q) H).eligible z && visibleLocal s Z t j H z
  have mask : sh = sh' := by unfold sh sh'; rw [eq]
  let G := kidGate s Z t j (s ∆ P) H
  let G' := kidGate s Z t j (s ∆ splice P Q) H
  let w := fun i : ↥(wallKids s Z t j H) =>
    atVector s Z t j i.val (prev i.val) (Q i).card (Q i)
  let A' := tightTable s Z t j ps
  have equiv (a) (b) :
      (Named.full_test (U := region s Z t j (s ∆ P)) (base := (setup s Z N).base)
        (g := gate s Z t j (s ∆ P) H) a A' sh β G w).det ≠ 0 ↔
      (Named.full_test (U := region s Z t j (s ∆ splice P Q)) (base := (setup s Z N).base)
        (g := gate s Z t j (s ∆ splice P Q) H) b A' sh' β G' w).det ≠ 0 := by
    rw [mask]
    exact Named.full_test_congr a b _ _ _ _ _ _ rfl (congrArg Shell.Contact.Gate.b eq)
      (fun _ => rfl) (fun z _ out => c.src.splice_region P inc z out)
  exact ⟨fun ⟨a,r⟩ => ⟨bal.mp a,(equiv _ _).mp r⟩,
    fun ⟨b,r⟩ => ⟨bal.mpr b,(equiv _ _).mpr r⟩⟩

theorem cached_iff (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (sub : P ⊆ localSupport univ H)
    (original : BelowOK s Z t j H P)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    CachedProbe s Z t j ps H prev P β ↔
    ∃ Q, Listed s Z t j H prev P Q ∧ β (wallColumn s Z t j ps H (splice P Q)) ≠ 0 := by
  constructor
  · rintro ⟨a,Q,ok,nz⟩
    have sel : Listed s Z t j H prev P Q := by
      intro i
      obtain ⟨m,inc,len⟩ := ok i
      exact ⟨inc,len.symm,by rw [len]; exact m⟩
    refine ⟨Q,sel,(splice_probe c cut valid sub original sel β).mp ⟨a,?_⟩⟩
    simp_rw [fun i => (sel i).2.1.symm]
    exact nz
  · rintro ⟨Q,sel,pass⟩
    obtain ⟨a,nz⟩ := (splice_probe c cut valid sub original sel β).mpr pass
    refine ⟨a,Q,fun i => ⟨?_,(sel i).1,(sel i).2.1.symm⟩,?_⟩
    · simpa only [(sel i).2.1] using (sel i).2.2
    · simp_rw [fun i => (sel i).2.1]
      exact nz

/-- A parent column is spanned by genuine parent columns using only
stored children of the same lengths and unchanged direct real pairs.
An existential set of test witnesses is never enumerated by the code. -/
theorem splice_span (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (sub : P ⊆ localSupport univ H) :
    wallColumn s Z t j ps H P ∈ Submodule.span F
      {z | ∃ Q, Listed s Z t j H prev P Q ∧ splice P Q ⊆ localSupport univ H ∧
        (splice P Q).card = P.card ∧ (splice P Q ∩ s).card = (P ∩ s).card ∧
        wallColumn s Z t j ps H (splice P Q) = z} := by
  apply Shell.span_iff_detect.mpr
  intro β pass
  have original : BelowOK s Z t j H P := ((c.child_probe cut P β).mp pass).1
  obtain ⟨Q,sel,nz⟩ := (cached_iff c cut valid sub original β).mp
    (cached_probe c cut valid β pass)
  have inc := fun i => (sel i).1
  exact ⟨_,⟨Q,sel,splice_sub sub inc,(c.src.splice_card inc (fun i => (sel i).2.1)).symm,
    (below_counts c cut valid original sel).symm,rfl⟩,nz⟩

end Static
end UMP.HI.PhaseLink.Reduced
