import UMP.HIShellRest
import UMP.HIShellGroupSchedule
import UMP.HIRecordedContacts

/-!
# The static contract of an arbitrary recorded hit

The group table and the cofactor map are fixed before the choice of
proposal. On a square frame the comparison is a chain of determinant
identities, unit scalings and deletion of isolated forced pairs.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Sum Matrix
open Face.Stair Face.Stair.Wires
open scoped symmDiff
set_option synthInstance.maxSize 8192

variable {F : Type} [Field F] {n r N j a : ℕ} {s v Q : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
    {S : Support (Node n r N)}

variable {D : Finset (Fin r)}

theorem Contacts.after_col (c : Contacts h t j ps)
    (i : Opened (counts s Z t j Q) ↥D) :
    ((sheets c Q D).submatrix id (survivorIndex s Z t j Q D)).col i =
      liveArgument c Q D i := by
  rcases i with ⟨p|e,_⟩|⟨p|e,_⟩|z
  · rfl
  · rfl
  · change localColumn s Z t j ps p.val (localSupport Q p.val) =
      localColumn s Z t j ps p.val (Face.Stair.part (groupOf s Z t j) Q (inl p))
    rw [c.src.group_part]
    rfl
  · rfl
  · rfl

theorem Contacts.after_matrix (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (Q : UMP.Selection n) (sub : D ⊆ Z) :
    let w := survivorIndex s Z t j Q D
    (raw c Q D).submatrix w w =
      (Face.Stair.boundary ((ports c).matrix (gradedForm s Z t j ps))
        (groupColumn s Z t j ps) (groupOf s Z t j) (counts s Z t j Q) D Q).submatrix
          (Dormant.port _ D) (Dormant.port _ D) := by
  intro w
  rw [c.pull_actual levels Q sub _ c.after_col]
  ext i k
  rfl

theorem Contacts.raw_boundary (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (Q : UMP.Selection n) (sub : D ⊆ Z) :
    (raw c Q D).det ≠ 0 ↔
      (Face.Stair.boundary ((ports c).matrix (gradedForm s Z t j ps))
        (groupColumn s Z t j ps) (groupOf s Z t j) (counts s Z t j Q) D Q).det ≠ 0 := by
  let e := Equiv.ofBijective _ (Dormant.port_bijective (counts s Z t j Q) D)
  refine (c.remove_idle sub Q).trans ?_
  have eq := c.after_matrix levels Q sub
  dsimp only at eq
  rw [eq]
  exact iff_of_eq (congrArg (fun x : F => x ≠ 0) (det_submatrix_equiv_self e _))

/-- The universal quantifier includes singular, off-dimension and empty
proposals. Only the proof for the square case materializes a frame. -/
theorem Contacts.contracts (c : Contacts h t j ps) (levels : GoodLevels s Z t j) :
    Contracts ((ports c).matrix (gradedForm s Z t j ps))
      (groupOf s Z t j) (groupColumn s Z t j ps) h j := by
  obtain ⟨law,_,bi⟩ := ports_law c
  apply c.contracts_of_printed law c.src.group_sides (fun _ => rfl) bi
  intro a W Q _ _ I fi di L S f
  exact (f.raw_iff c).trans (c.raw_boundary levels Q sdiff_subset)

open UMP.Shell.Chain

/-- Every table property below belongs to the log returned on this
particular input. No guessed pivot sequence or calibration is supplied. -/
theorem scheduleLog_contracts [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) {k : ℕ} {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    let c := scheduleLog_contacts h good bound hit
    let B := (ports c).matrix (gradedForm s Z t j (ds.map Step2.pivot))
    let g := groupOf s Z t j
    let X := groupColumn s Z t j (ds.map Step2.pivot)
    let b := Face.Stair.Layout.exterior (r := r) (E := Node n r N ⊕ Node n r N → F)
      (tipBit s Z t j)
    Contracts B g X h j ∧ Law B ∧
      Complementary (2*j+1) (Face.Stair.Layout.stage (ports c).start (2*j+1)) B ∧
      Complementary 1 b B ∧ LocalSides X g s b := by
  let c := scheduleLog_contacts h good bound hit
  obtain ⟨law,grade,bi⟩ := ports_law c
  exact ⟨c.contracts (schedule_levels h good bound (scheduleLog_hit hit).1),
    law,grade,bi,c.src.group_sides⟩

end UMP.HI.PhaseLink.Reduced
