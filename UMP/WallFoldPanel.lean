import UMP.WallFoldGroup

/-! # Compressing one panel in both coordinates

The row at y reads the port of its mate. The grade guard and the
reachability of y must be kept separately in its key. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut UMP.Restore
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {K : Type} [DecidableEq K]
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f top : ℕ}

namespace Fold
open Finset
def rowKey (key : Position m → K) (allow live : Position m → Bool) (x : Position m) :=
  (key (swap x),allow x,live x)

def entries (key : Position m → K) (allow live : Position m → Bool)
    (B : Position m → Position m → F) :=
  ∑ y : Idx (rowKey key allow live), ∑ x : Idx key,
    if B (pick (rowKey key allow live) y) (pick key x) ≠ 0 then 1 else 0

def allowed (a : Position m → ℕ) (h f : ℕ) (x : Position m) :=
  decide (a x = f+1 ∧ a (swap x) = 2*h+1-f)

instance idxHash (key : Position m → K) : Hashable (Idx key) where
  hash x := match pick key x with
    | .inl i => hash (2*i.val)
    | .inr (.inl i) => hash (2*i.val+1)
    | .inr (.inr false) => hash (2*m)
    | .inr (.inr true) => hash (2*m+1)

variable {R C : Type}
    (B : R → C → F) (live : R → Bool) (rs : List R) (cs : List C)

def label (F : Type) [Field F] (b : R → Bool) (x : R) (_ : Unit) : F := if b x then 1 else 0

omit [DecidableEq F] in
theorem flag (x : R) : live x = true ↔ Live (label F live) x := by
  cases h : live x <;> simp [Live,label,h]

def toLive (F : Type) [Field F] (b : R → Bool) (x : R) : Option (ActiveRows (label F b) id) :=
  if h : b x then some ⟨x,(flag b x).mp h⟩ else none

def byCol (x : C) := (rs.filter fun y => decide (B y x ≠ 0)).filterMap (toLive F live)

def byRow (y : R) := cs.filter fun x => decide (B y x ≠ 0)

theorem listed (nd : rs.Nodup) (full : ∀ y, y ∈ rs) :
    Supports (Beta.restrict B id (label F live)) (byCol B live rs) := by
  have iff (x : R) (u : ActiveRows (label F live) id) :
      toLive F live x = some u ↔ x = u.val := by
    have on := (flag live _).mpr (show Live (label F live) u.val from u.property)
    by_cases eq : x = u.val
    · subst x; simp [toLive,on]
    · simp [toLive,eq,Subtype.ext_iff]
  constructor
  · intro x
    apply List.Nodup.filterMap _ (nd.filter _)
    exact fun i j u hi hj => ((iff i u).mp hi).trans ((iff j u).mp hj).symm
  · intro x u
    change u ∈ byCol B live rs x ↔ B u.val x ≠ 0
    simp only [byCol,List.mem_filterMap,List.mem_filter,full,true_and,decide_eq_true_eq,
      iff,exists_eq_right]

end Fold
end UMP.Shell.Chain.Probe.Sweep
