import UMP.UnitRootRead

/-! # Both bitmap dimensions are bounded on the actual gathered paths -/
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

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem id_bound (g : ShellGroup s Z t j) :
    Flags.idOf (v.name g) < n + width n r N * (j+1) := by
  rcases g with u|e
  · have b : UnitWall.Packed.slot (v.handle u) < width n r N * (B.atlas.rows.size+1) :=
      UnitWall.Packed.ring_fit (v.known u)
    rw [v.fit.sound.size] at b
    exact Nat.add_lt_add_left b _
  exact lt_of_lt_of_le e.val.isLt (Nat.le_add_right _ _)

theorem dimensions {xs : List (Token n r N)} {S : Finset (Item o)}
    (rel : v.Related xs S) :
    Flags.sizeX (xs.map pos) ≤ n + width n r N * (j+1) ∧
      Flags.sizeY (xs.map pos) ≤ 2*j+1 := by
  constructor
  · apply Flags.span_le
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,_,rfl⟩ := (rel _).mp u
    exact v.id_bound p.1
  apply Flags.span_le
  intro x m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,_,rfl⟩ := (rel _).mp u
  exact ((p.2.1.isLt.trans_le (ceiling_le _ _)).trans_le (min_le_right _ _)).trans_le
    (Nat.sub_le _ _)

theorem area_bound {xs : List (Token n r N)} {S : Finset (Item o)}
    (rel : v.Related xs S) :
    Flags.area (xs.map pos) ≤ 4*((j+1)*(j+1)*width n r N) := by
  obtain ⟨x,y⟩ := v.dimensions rel
  have nle : n ≤ width n r N := by unfold width; omega
  have big : width n r N ≤ width n r N*(j+1) := Nat.le_mul_of_pos_right (width n r N) (Nat.succ_pos j)
  calc
    _ ≤ (2*(j+1))*(2*(width n r N*(j+1))) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

end Linked
end UMP.UnitRoot
