import UMP.UnitFoldStep

/-!
# Materializing the upper pages in physical order

At each step the axes have at most four copies per ordinal. The second
counter includes probes on the raw descriptors, the first records
stack visits and candidate work. The size of the returned pages also
pays for the two orientations of each saved witness. The first term
in the charge reserves one scan of the physical domain per layer,
including the zero layer. All three kinds of scans have scalar bodies.
-/
namespace UMP.UnitFold
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096

variable {F K J X : Type} {m : ℕ}
variable [Field F] [DecidableEq F] [DecidableEq K]
    (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool)
    (arcs : ℕ → List (K × K))

def book : ℕ → (Pages m × ℕ) × ℕ
  | 0 => (([(center g h,[])],0),0)
  | i+1 =>
    let old := book i
    let f := h+1+i
    let z := step (panel M g h f) (current old.1.1) key (allowed g h f) (live f) (arcs i)
    let out := z.1.2.2
    (((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2)

theorem book_eq [Hashable K] (l : ℕ) :
    book key M g h live arcs l = directIndexedBook key M g h live arcs l := by
  induction l with
  | zero => rfl
  | succ i ih =>
    rw [book,directIndexedBook,ih,step_eq]

def run (l : ℕ) :=
  let a := book key M g h live arcs l
  (a.1.1,50000*((l+1)*(2*m+2) + (a.2 + a.1.2 + Sweep.size a.1.1)))

end UMP.UnitFold
