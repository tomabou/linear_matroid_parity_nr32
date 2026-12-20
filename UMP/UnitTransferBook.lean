import UMP.UnitTransferLevel

/-! # Sum over the actual reverse history, including empty levels -/
namespace UMP.UnitCost.Transfer
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
open UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K J F : Type} {m d n : ℕ} [Field F] [DecidableEq F] (A : PairMatrix F d n)

variable [DecidableEq K] {key : Position m → K} (a : Axis key)
    (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ)
    (h : ℕ) (live : ℕ → Position m → Bool) (arcs : ℕ → List (K × K))

def history : ℕ → UnitWall.Upper m × ℕ
  | 0 => ((([(center g h,[])],0),0),0)
  | i+1 =>
    let p := history i
    let old := p.1
    let f := h+1+i
    let t := level A a (panel M g h f) (current old.1.1) (allowed g h f) (live f) (arcs i)
    let z := t.1
    let out := z.1.2.2
    ((((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2),
      p.2+t.2)

theorem history_spec (t : ℕ) :
    let z := history A a M g h live arcs t
    let p := a.book M g h live arcs t
    z.1 = p ∧ z.2 ≤ 10000*(t*(2*m+2)+p.2+p.1.2) := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    let f := h+1+i
    let l := current (a.book M g h live arcs i).1.1
    obtain ⟨e,c⟩ := level_spec A a (panel M g h f) l (allowed g h f) (live f) (arcs i)
    dsimp only [f,l] at e c
    simp only [history,Axis.book,ih.1,e,Nat.succ_mul i (2*m+2)]
    exact ⟨by first | rfl | trivial, by omega⟩

end UMP.UnitCost.Transfer
