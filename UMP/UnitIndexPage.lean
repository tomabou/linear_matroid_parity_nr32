import UMP.UnitIndexLayout
import UMP.UnitSlotCells
import UMP.UnitUnpack

/-! # Two-word wall names and the checked array for a recovered path -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced

/-- The ordinal of a vertex is in [0,width). The address is
page*width+ordinal. The fixed allowance includes reading the two
components, forming the ordinal, and passing the arguments. -/
def page (n r N : ℕ) : Layout (ID n r N) where
  addr := UnitWall.Packed.slot
  inj := UnitWall.Packed.injective
  fee := 32
  apply B cap x :=
    let y := Code.timesTo.run B (cap,x.1,width n r N)
    let z := Code.plusTo.run B (cap,y.1,wallID x.2)
    (z.1,y.2+z.2+28)
  correct B cap x := by
    simp only [UnitWall.Packed.slot,Code.run]
    constructor <;> omega

def inside (h : ℕ) : Ticket n r N → Prop
  | .inl _ => True
  | .inr (q,_,_) => (page n r N).addr q < h

def Fit (b : Buffers ℕ) (xs : List (Ticket n r N)) :=
  xs.length ≤ b.2.size ∧ ∀ z ∈ xs, inside b.1.size z

def Space (a : Atlas (Node n r N)) (l : ℕ) (b : Buffers ℕ) :=
  (UnitWall.Packed.slots a).width ≤ b.1.size ∧ 3*l+2 ≤ b.2.size

variable {a : Atlas (Node n r N)} {l : ℕ} {b : Buffers ℕ} {D : Bank n r N F}
    {xs : List (Ticket n r N)}

omit [Field F] [DecidableEq F] in
theorem fits (ok : Space a l b) (len : xs.length ≤ 3*l+2)
    (allowed : ∀ x ∈ xs, legal a D x) : Fit b xs := by
  refine ⟨len.trans ok.2,?_⟩
  rintro (i|⟨q,k,u⟩) h
  · trivial
  exact lt_of_lt_of_le (UnitWall.Packed.ring_fit (allowed _ h).1) ok.1

end Traces

end UMP.UnitCost.DirectIndex
