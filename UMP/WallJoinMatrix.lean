import UMP.WallExpand
import UMP.WallProbeSideEntries

/-! # The numerical alternating form of a physical unit chain

The input is the list of actual records. In particular no decoded
support, conditional choice of an array index, or test success is used
by this matrix. Multiple exits of a single child, including a parent's
start in that child, do not have an ordinary coefficient between them.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Face.Stair Matrix
abbrev Test (n r N : ℕ) (F : Type) [Field F] :=
  (Node n r N ⊕ Node n r N → F) →ₗ[F] F
abbrev Aug (n r N : ℕ) := Option (Node n r N ⊕ Node n r N)
abbrev EndsAt {F : Type} (xs : List (Records.Pair n r N F)) := Address xs Bool
abbrev ProbeAt {F : Type} (xs : List (Records.Pair n r N F)) (F' : Type) :=
  Matrix (EndsAt xs) (EndsAt xs) F'
variable [Field F]
section
variable (s Z t j H ps xs) (k : ℕ) (β : Test n r N F)

def first : Fin n ⊕ Wall n r N → Port n r N F
  | inl e => atom s Z t j e false
  | inr C => entrance s Z t j H C 1

def rawValue : EndsAt xs → Node n r N ⊕ Node n r N → F
  | inl a => (first s Z t j H a).value
  | inr (inl i) => (xs.get i).exit.value
  | inr (inr false) => (anchor s Z t j H).value
  | inr (inr true) => 0

def probe (xs : List (Records.Pair n r N F)) : EndsAt xs := inr (inr true)

def physicalPanel : Matrix (Aug n r N) (EndsAt xs) F :=
  Matrix.of fun z x => if x = probe xs then (Pi.single none 1 : Aug n r N → F) z
    else Named.pad _ F (rawValue s Z t j H xs x) z

def clash (tip : Node n r N) : EndKey n r N → EndKey n r N → Bool
  | inl (inr C,true), inl (inr J,true) => decide (C = J)
  | inl (inr C,true), inr false => decide (tip ∈ C)
  | inr false, inl (inr C,true) => decide (tip ∈ C)
  | _, _ => false

def raw :=
  Face.Stair.Wall.pull (Named.both (tightTable s Z t j ps) (stageMask s Z t j H k) β)
    (physicalPanel s Z t j H xs)

def numeric : ProbeAt xs F :=
  Matrix.of fun x y =>
    if clash (lookupTip s Z t j H) (collapseKey xs x) (collapseKey xs y)
      then 0 else raw s Z t j H ps xs k β x y

/-- One slot on each side of every record, the start and the test. -/
def expandedTest := physical s Z t j H xs (numeric s Z t j H ps xs k β)

theorem panel_col (x : EndsAt xs) (nx : x ≠ probe xs) :
    (physicalPanel s Z t j H xs).col x = Named.pad _ F (rawValue s Z t j H xs x) := by
  funext z
  simp only [col_apply,physicalPanel,of_apply,ite_eq_right nx]

theorem panel_probe : (physicalPanel s Z t j H xs).col (probe xs) = Pi.single none 1 := by
  funext z
  simp [physicalPanel]

theorem numeric_test (x : EndsAt xs) (nx : x ≠ probe xs) :
    numeric s Z t j H ps xs k β (probe xs) x =
      -β (Named.maskedVector (stageMask s Z t j H k) (rawValue s Z t j H xs x)) := by
  have unclash : clash (lookupTip s Z t j H) (collapseKey xs (probe xs)) (collapseKey xs x) =
      false := by
    rcases x with (e|C)|(i|(_|_)) <;> rfl
  rw [numeric,of_apply,unclash,ite_eq_right (by decide),raw,Face.Stair.Wall.entry,
    panel_probe,panel_col _ _ _ _ _ _ x nx,Named.both_test_row]

theorem numeric_contact (x y : EndsAt xs) (nx : x ≠ probe xs) (ny : y ≠ probe xs) :
    numeric s Z t j H ps xs k β x y =
      if clash (lookupTip s Z t j H) (collapseKey xs x) (collapseKey xs y)
      then 0 else rawValue s Z t j H xs x ⬝ᵥ
        (Shell.Border.Cuts.alt (Matrix.of (tightTable s Z t j ps)) *ᵥ rawValue s Z t j H xs y) := by
  rw [numeric,of_apply,raw,Face.Stair.Wall.entry,panel_col _ _ _ _ _ _ x nx,
    panel_col _ _ _ _ _ _ y ny,Named.both_contact]

theorem raw_skew (x y : EndsAt xs) :
    raw s Z t j H ps xs k β x y = -raw s Z t j H ps xs k β y x := by
  rw [raw,Face.Stair.Wall.entry,Face.Stair.Wall.entry]
  exact eq_neg_of_add_eq_zero_left ((Named.both_alt _ _ _).swap _ _)

theorem raw_diag (x : EndsAt xs) : raw s Z t j H ps xs k β x x = 0 := by
  rw [raw,Face.Stair.Wall.entry]
  exact Named.both_alt _ _ _ _

theorem clash_swap (z : Node n r N) (x y : EndKey n r N) : clash z x y = clash z y x := by
  rcases x with ⟨(_|_),(_|_)⟩|(_|_) <;> rcases y with ⟨(_|_),(_|_)⟩|(_|_) <;>
    first | rfl | simp [clash,eq_comm]

theorem numeric_skew (x y : EndsAt xs) :
    numeric s Z t j H ps xs k β x y = -numeric s Z t j H ps xs k β y x := by
  rw [numeric,of_apply,of_apply,clash_swap]
  split
  · exact (neg_zero).symm
  · exact raw_skew _ _ _ _ _ _ _ _ _ _ _

theorem numeric_diag (x : EndsAt xs) : numeric s Z t j H ps xs k β x x = 0 := by
  simp [numeric,raw_diag]

theorem quiet (i : Fin xs.length) (dead : (xs.get i).exit.value = 0) (y : EndsAt xs) :
    installPin s Z t j H xs (numeric s Z t j H ps xs k β) (inr (inl i)) y = 0 := by
  have zero : (physicalPanel s Z t j H xs).col (inr (inl i)) = 0 := by
    rw [panel_col _ _ _ _ _ _ _ (by simp [probe])]
    exact (congrArg (Named.pad _ F) dead).trans (map_zero _)
  have num : numeric s Z t j H ps xs k β (inr (inl i)) y = 0 := by
    rw [numeric,of_apply,raw,Face.Stair.Wall.entry,zero,zero_dotProduct]
    exact ite_self _
  simp [installPin,pin,num]

end

end UMP.HI.PhaseLink.Reduced.Static.Join
