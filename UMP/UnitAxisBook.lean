import UMP.UnitAxisRows
import UMP.UnitFoldBook

/-! # The complete array-based reverse history of a wall -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

namespace Axis
variable [DecidableEq K] {key : Position m → K} (a : Axis key)
    [Field F] [DecidableEq F]

def step (B : Position m → Position m → F) (l : LayerEdges m)
    (allow mask : Position m → Bool) (es : List (K × K)) :=
  let b := a.build B allow mask es
  let o := a.applyRows (a.row allow mask) B mask b.rows b.cols l
  (o,b.work)

theorem step_eq [Hashable K] (B : Position m → Position m → F) (l : LayerEdges m)
    (allow mask : Position m → Bool) (es : List (K × K)) :
    a.step B l allow mask es = UnitFold.step B l key allow mask es := by
  simp only [step,build_eq,applyRows_eq,UnitFold.step]

variable (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ)
    (h : ℕ) (live : ℕ → Position m → Bool) (arcs : ℕ → List (K × K))

def book : ℕ → (Pages m × ℕ) × ℕ
  | 0 => (([(center g h,[])],0),0)
  | i+1 =>
    let old := book i
    let f := h+1+i
    let z := a.step (panel M g h f) (current old.1.1) (allowed g h f) (live f) (arcs i)
    let out := z.1.2.2
    (((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2)

theorem book_eq [Hashable K] (l : ℕ) :
    a.book M g h live arcs l = UnitFold.book key M g h live arcs l := by
  induction l with
  | zero => rfl
  | succ i ih => rw [book,UnitFold.book,ih,step_eq]

end Axis

end UMP.UnitFold.Packed
