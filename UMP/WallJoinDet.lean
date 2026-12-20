import UMP.WallJoinColumns
import UMP.WallDormant
import UMP.WallExpandDet
import UMP.WallPacketReduce

/-! # The exact expanded determinant at a recorded hit

Drop the private entrances and the idle ordinary children in parallel.
The coincidence of the columns at the remaining sites holds before any
choice of functional. There is no restriction on the parent side counts.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {d : Plan n r N} {ps : List (Frozen.Pivot (Node n r N))}
variable [Field F] {A : PairMatrix F r n} {h : Completed A s Z}
open Matrix
variable {k : ℕ}

theorem same_entry (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (can : Canonical s Z t j H prev (decode s Z t j H (extract xs)))
    (m : ℕ) (β : Test n r N F)
    (x y : EndsAt xs) (u w : EndSet s Z t j H xs)
    (tx : TerminalAddress xs x) (ty : TerminalAddress xs y)
    (ex : collapseKey xs x = u.val) (ey : collapseKey xs y = w.val) :
    numeric s Z t j H ps xs m β x y =
      commonTable s Z t j H prev ps m β
        (can.locate (bijection v c cut valid u).val)
        (can.locate (bijection v c cut valid w).val) := by
  have cols := same_col v c cut valid onTable pre can
  rw [numeric,of_apply,ex,ey,commonTable,Face.Stair.Wall.entry]
  split
  · rename_i cl
    have same : u = w := Subtype.ext (clash_same u.property w.property cl)
    subst w
    exact (Named.both_alt _ _ _ _).symm
  · rw [raw,Face.Stair.Wall.entry,cols x u tx ex,cols y w ty ey]

theorem surviving_det (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (l : Packet.listed s Z t j H prev k xs)
    (can : Canonical s Z t j H prev (decode s Z t j H (extract xs)))
    (m : ℕ) (β : Test n r N F) :
    let P := decode s Z t j H (extract xs)
    let f := can.locate ∘ (Subtype.val : Dormant.K s Z t j H P → _)
    (expandedTest s Z t j H ps xs m β).det =
      ((commonTable s Z t j H prev ps m β).submatrix f f).det := by
  intro P f
  obtain ⟨onTable,pre,ends,_⟩ := l
  have v := extract_valid c cut onTable pre ends
  let e := bijection v c cut valid
  let M := (commonTable s Z t j H prev ps m β).submatrix f f
  exact (det_physical c cut onTable pre (numeric s Z t j H ps xs m β)
    (M.submatrix e e) (same_entry v c cut valid onTable pre can m β)).trans
      (det_submatrix_equiv_self e M)

/-- The factor is nonzero and independent of both the test and its grade.
The formula includes zero determinants and characteristic two. -/
theorem det_identity (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (l : Packet.listed s Z t j H prev k xs)
    (m : ℕ) (β : Test n r N F) :
    let P := decode s Z t j H (extract xs)
    let can : Canonical s Z t j H prev P := (l.spec c cut valid).2.2
    ((commonTable s Z t j H prev ps m β).submatrix can.locate can.locate).det =
      (∏ i, Dormant.weight s Z t j ps H P i ^ 2) *
        (expandedTest s Z t j H ps xs m β).det := by
  intro P can
  exact (Dormant.remove_idle_det can c cut valid m β).trans
    (congrArg (_ * ·) (surviving_det c cut valid l can m β).symm)

theorem minor_iff (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (l : Packet.listed s Z t j H prev k xs)
    (β : Test n r N F) :
    Packet.minor s Z t j ps H prev k xs β ↔ (expandedTest s Z t j H ps xs k β).det ≠ 0 := by
  let P := decode s Z t j H (extract xs)
  let can := (l.spec c cut valid).2.2
  have result :
      ((commonTable s Z t j H prev ps k β).submatrix can.locate can.locate).det ≠ 0 ↔
        (expandedTest s Z t j H ps xs k β).det ≠ 0 := by
    rw [det_identity c cut valid l k β,mul_ne_zero_iff,and_iff_right (Dormant.factor_ne c H P)]
  exact ⟨fun ⟨_,ok⟩ => result.mp ok,fun ok => ⟨can,result.mpr ok⟩⟩

theorem expanded_iff (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (len : xs.length = k) (β : Test n r N F) :
    (expandedTest s Z t j H ps xs k β).det ≠ 0 ↔
      Packet.listed s Z t j H prev k xs ∧ Packet.minor s Z t j ps H prev k xs β := by
  refine ⟨fun nz => ?_,fun ⟨l,u⟩ => (minor_iff c cut valid l β).mp u⟩
  have l : Packet.listed s Z t j H prev k xs :=
    ⟨onTable,Shell.Chain.prefix_of_det (owner xs) (step xs) _ nz,
     ends_of_det (quiet s Z t j H ps xs k β) nz,len⟩
  exact ⟨l,(minor_iff c cut valid l β).mpr nz⟩

/-- A test on any genuine real support can be detected on the
physical records, including when canonicalization changes that support. -/
theorem physical_detect (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (inside : P ⊆ localSupport univ H) (len : P.card = k) (pos : 0 < k)
    (β : Test n r N F) (ok : Named.LocalTest s Z t j ps H P β) :
    ∃ xs, (∀ p ∈ xs, p ∈ table s Z t j H prev) ∧ xs.length = k ∧
      (expandedTest s Z t j H ps xs k β).det ≠ 0 := by
  subst k
  obtain ⟨ys,onTable,pre,last,num,_,pass⟩ := realize_test c cut valid inside pos β ok
  have l : Packet.listed s Z t j H prev P.card ys := ⟨onTable,pre,last,num⟩
  exact ⟨ys,onTable,num,(minor_iff c cut valid l β).mp ((l.screen c cut valid β).mp pass)⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
