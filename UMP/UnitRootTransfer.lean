import UMP.UnitRootMatrix
import UMP.UnitTowerBridge

/-! # Coupling the two stack runs for the physical root table -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Root.UnitStep Root.UnitStep.Stack
open scoped symmDiff
variable [DecidableEq F] {U : Book n r N}

def stack (B : Catalog n r N F) (U : Book n r N) (j : ℕ) :=
  Tower.build F (Number U) (bottom B U j) (upper B U j) (enumerate U) (j+1)

def specification (o : WallOutput s Z t j) :
    Tower F (Vertex o) (↥Z) (Levels o (j+1)) :=
  Tower.build F (Levels o) (bottomRef o) (upperRef o) (ordering o) (j+1)

def comparison (B : Catalog n r N F) (D : Bank n r N F) (U : Book n r N) (j : ℕ) :=
  let b := stack B U j
  Stack.phase b.d (queries U j) (b.load (matrix B D j) fun _ => true)

def reference (o : WallOutput s Z t j) (ps : List (Pivot (Node n r N))) :=
  let b := specification o
  Stack.phase b.d (central o) (b.load (truth o ps) fun _ => true)

def result (o : WallOutput s Z t j) (ps : List (Pivot (Node n r N))) : Logged.Outcome n r :=
  let z := reference o ps
  let p := readStack s j (specification o) z.pivots z.table
  ⟨p.1,p.2,z.pivots.length,z.visits⟩

theorem pass_eq (o : WallOutput s Z t j) (ps : List (Pivot (Node n r N))) :
    result o ps = (o.pass ps).run := by
  rfl

namespace Linked
variable (v : Linked h t j ps B D o)
include v

noncomputable def transfer : UnitBand.Bridge (v.equiv 0) (v.equiv (j+1))
    (fun u p => u = v.castSite p) (matrix B D j) (truth o ps)
    (stack B (book B D j Z) j) (specification o) :=
  UnitBand.bridge (B := Number (book B D j Z)) (B' := Levels o)
    (x := bottom B (book B D j Z) j) (y := upper B (book B D j Z) j)
    (x' := bottomRef o) (y' := upperRef o) (o := enumerate (book B D j Z)) (o' := ordering o)
    (H := fun u p => u = v.castSite p) (A := matrix B D j) (A' := truth o ps)
    v.equiv v.bottom_eq v.upper_eq (by
      intro i x y
      rw [v.bottom_eq,v.upper_eq,v.cell_eq]) v.enumerated (j+1)

theorem phase_eq :
    reference o ps = UnitBand.move (v.equiv (j+1)) v.transfer.state v.transfer.steps
      v.transfer.cells (comparison B D (book B D j Z) j) :=
  v.transfer.run v.queried

omit [DecidableEq F] in
theorem count_source : Fintype.card (Number (book B D j Z) 0) ≤ r := by
  rw [Fintype.card_congr (v.equiv 0)]
  change Fintype.card (↥Z) ≤ r
  simpa using card_le_univ Z

theorem visits :
    (comparison B D (book B D j Z) j).visits = (result o ps).visits := by
  unfold result
  rw [v.phase_eq]
  rfl

theorem gains :
    (comparison B D (book B D j Z) j).pivots.length = (result o ps).gains := by
  unfold result
  rw [v.phase_eq]
  exact (List.length_map _).symm

end Linked
end UMP.UnitRoot
