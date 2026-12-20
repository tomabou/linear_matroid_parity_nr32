import UMP.HIShellActive
import UMP.RootVisitsMeter

/-! # Address correspondence between a stack path and a physical minor -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum Root.UnitStep.Stack
open scoped symmDiff
variable {I J R E F : Type} {n r a k : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    [Field F] {g : Fin n → I} {s t : Selection n} {w : Tape I n}
    {Z W : Finset (Fin r)} {B : Table I E F r} {x : I → Selection n → E}
    {b : Tower F (Cell L m r) ↥Z R} {qs : List (R × R)}

def SourceMask (b : Tower F (Cell L m r) ↥Z R) (y : b.M) (W : Finset (Fin r)) : Prop :=
  ∀ z : ↥Z, b.mask y z = true ↔ z.val ∈ W

/-- Only an address correspondence, independent of tapes and histories.
The grid must report precisely the selected pairs in some order. -/
def Unroll (a : ℕ) (J : Type) (b : Tower F (Cell L m r) ↥Z R)
    (qs : List (R × R)) : Prop :=
  ∀ (y : b.M) W, SourceMask b y W → ∀ i j t, (i,j) ∈ qs → b.base y i j t →
    ∃ (q : J → Index L m) (src : Fin 2 → Fin r)
      (e : Fin 2 × Fin (2*a+1+1) ≃ Shell.Chain.V J (Fin 2)),
      (∀ l, src l ∈ W) ∧ b.grid.points a i j t = Shell.Chain.choose q src ∘ e ∧
      SourceMask b (b.d.commit y i j t) (W \ univ.image src)



/-- Converse coverage is needed only for nonzero tests of live records. -/
def Rolls (start tip : I → ℕ) (a : ℕ) (J : Type) [Fintype J] [DecidableEq J]
    (b : Tower F (Cell L m r) ↥Z R) (qs : List (R × R)) : Prop :=
  ∀ (D : Matrix (Cell L m r) (Cell L m r) F) (y : b.M) W,
    Complementary (2*a+1) (height start (2*a+1)) D →
    W ⊆ Z → SourceMask b y W →
    ∀ (q : J → Index L m) (src : Fin 2 → Fin r),
    (∀ j, Live start tip (2*a+1) (q j)) → (∀ l, src l ∈ W) →
    (D.submatrix (choose q src) (choose q src)).det ≠ 0 →
    ∃ p, Candidate (Minor b.grid a D (b.base y)) qs p

end UMP.HI.Face.Stair.Layout
