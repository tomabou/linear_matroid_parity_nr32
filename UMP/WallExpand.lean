import UMP.WallRecordMinor
import UMP.HIWallAnchorChain

/-! # Physical addresses after eliminating the private entrances

A direct pair has two ends. A moving child has a last exit and, unless
it inherited the starting tip, its first entrance. The anchor survives
exactly when no inheriting child moved. There is always one probe.
The keys below are for the comparison of determinants. The matrix itself
is indexed by the two positions per actual record and the two extra slots.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

abbrev EndKey (n r N : ℕ) := ((Fin n ⊕ Wall n r N) × Bool) ⊕ Bool

variable {F : Type} {n r N : ℕ}
variable (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (xs : List (Pair n r N F))

/-- False denotes an entrance or the starting tip. True denotes an exit or the probe. -/
def collapseKey : Address xs Bool → EndKey n r N
  | .inl a => .inl (a,false)
  | .inr (.inl i) => .inl (owner xs i,true)
  | .inr (.inr b) => .inr b

def TerminalAddress : Address xs Bool → Prop
  | .inr (.inl i) => ∀ p ∈ xs, p.owner = (xs.get i).owner → p.index ≤ (xs.get i).index
  | _ => True

def survive : EndKey n r N → Prop
  | .inl (.inl e,_) => e ∈ (extract xs).atoms
  | .inl (.inr C,b) => C ∈ wallKids s Z t j H ∧ 0 < (extract xs).count C ∧
      (b = true ∨ lookupTip s Z t j H ∉ C)
  | .inr false => ∀ C ∈ wallKids s Z t j H, lookupTip s Z t j H ∈ C → (extract xs).count C = 0
  | .inr true => True

instance surviveDec : DecidablePred (survive s Z t j H xs) := by
  rintro (⟨e|C,b⟩|b)
  · simp only [survive]; infer_instance
  · simp only [survive]; infer_instance
  · cases b <;> simp only [survive] <;> infer_instance

abbrev EndSet := {z : EndKey n r N // survive s Z t j H xs z}

def pin : Address xs Bool → Bool
  | .inl (.inr C) => decide (lookupTip s Z t j H ∈ C)
  | _ => false

theorem terminal_count {xs : List (Pair n r N F)} {i : Fin xs.length} {C : Wall n r N}
    (term : TerminalAddress xs (.inr (.inl i))) (own : (xs.get i).owner = .inr C) :
    (xs.get i).index = (extract xs).count C := by
  refine le_antisymm (extract_le (xs.get_mem i) own) ?_
  change (indices xs C).sup id ≤ (xs.get i).index
  refine Finset.sup_le ?_
  intro m hm
  obtain ⟨p,mp,ep,rfl⟩ := mem_indices.mp hm
  exact term _ mp (ep.trans own.symm)

variable [Field F]
variable (B : Matrix (Address xs Bool) (Address xs Bool) F)

/-- The inherited entrance has only a private edge to the original starting slot.
No test of whether any inheriting record was selected is needed. -/
def installPin : Matrix (Address xs Bool) (Address xs Bool) F :=
  Matrix.of fun u v =>
    if pin s Z t j H xs u then (if v = .inr (.inr false) then 1 else 0)
    else if pin s Z t j H xs v then (if u = .inr (.inr false) then -1 else 0)
    else B u v

def physical := expanded (owner xs) (step xs) (installPin s Z t j H xs B)

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
