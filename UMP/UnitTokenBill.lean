import UMP.UnitTokenBound

/-! # Clearing the bitmap and processing all its keys fit the readout fee -/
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

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem flags_bill (out : Output B (book B D j Z) j) :
    let xs := readPaths B (book B D j Z) j out.pivots
    let cells := Flags.area (xs.map pos)
    10*(100*(cells+xs.length+1)) ≤ (readout s B D (book B D j Z) j out).2 := by
  intro xs cells
  have ar : cells ≤ 4*((j+1)*(j+1)*width n r N) :=
    v.area_bound (v.read_all out.pivots)
  have len : xs.length ≤ 4*((j+1)*(j+1)*out.pivots.length) := by
    calc
      xs.length ≤ 2*(2*j+1+1)*out.pivots.length := path_size B (book B D j Z) j out.pivots
      _ ≤ 4*((j+1)*(j+1))*out.pivots.length := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  dsimp only [readout]
  simp only [Nat.mul_add _ (width n r N+1) out.pivots.length,
    Nat.mul_add _ (width n r N) 1]
  omega

end Linked
end UMP.UnitRoot
