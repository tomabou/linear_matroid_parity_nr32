import UMP.UnitTransferQuery
import UMP.UnitTransferActive

/-! # Accounting for all minor tests of one panel, without a support hypothesis -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

variable (pos : C → Fin w) (es : List (C × C)) (U : I → C → F) (S : I → List C)
    (rows : List I)

def execute : Output C R I × ℕ :=
  let p := pass A M D pos es
  let l := links A M D pos es
  let q := many A M pos p.1 U S rows
  (⟨l.1.2,q.1⟩,p.2+l.2+q.2+8)

def expected : Output C R I :=
  ⟨(extend pos M D es).2,replies M pos (fill pos M D es) U S rows⟩

/-- The volume already carried by the upper history pays for both
pivot passes, the spokes and up to two minor tests per inspected
ticket. The terms outside that volume cover the two initial arrays,
forest edges and row and column scan control. -/
theorem execute_spec :
    let z := execute A M D pos es U S rows
    let o := expected M D pos es U S rows
    z.1 = o ∧ z.2 ≤ 19+10*w+690*es.length+62*rows.length+56*nnz rows S+
      9700*candidates D es o := by
  obtain ⟨p,hp⟩ := pass_spec A M D pos es
  obtain ⟨l,hl⟩ := links_spec A M D pos es
  obtain ⟨q,hq⟩ := many_spec A M pos _ U S (narrow M D pos es) rows
  dsimp only [execute,expected]
  rw [p,l,q]
  refine ⟨rfl,?_⟩
  dsimp only [candidates,Output.visits]
  unfold vol at hp hl
  omega

end UMP.UnitCost.Transfer
