import UMP.UnitIndexPieces

/-! # A reusable pair of physical buffers for path decoding -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

def decode (D : Bank n r N F) (xs : List (Ticket n r N)) (b : Buffers ℕ) :=
  let z := build A b xs
  let w := copy A D z.1 xs
  ((w.1,z.1.mem),z.2+w.2+6)

theorem decoded (h : Space a l b) (len : xs.length ≤ 3*l+2)
    (allowed : ∀ x ∈ xs, legal a D x) :
    let z := decode A D xs b
    z.1.1 = unpack D xs ∧ Space a l z.1.2 ∧
      z.2 ≤ 10 + 324*xs.length + 20*z.1.1.length := by
  have ok := built A (fits h len allowed)
  obtain ⟨out,fee⟩ := copy_eq A D (build A b xs).1 xs
  have same : (build A b xs).1.get (page n r N) = (tops xs).get (fun _ => 0) :=
    funext ok.out
  have span : Space a l (build A b xs).1.mem :=
    ⟨h.1.trans_eq ok.ok.span.symm,h.2.trans_eq ok.room.symm⟩
  dsimp only [decode]
  rw [same] at out
  have cost := ok.fee
  exact ⟨out,span,by omega⟩

end Traces

end UMP.UnitCost.DirectIndex
