import UMP.UnitBlocks

/-! # Price of the root enumerations

The incidence term includes reading each maximal wall in order to mark
the covered pairs. One bounded bucket pass sorts the blocks. Computing
the heights inspects at most 2*j+1 row headers per block. Each emitted
record needs one parity test and a scatter to its layer. Each layer is
read once, emitting at most two ends per record, and the source scan is
linear. The second pass for measuring list lengths is included.
-/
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

def layoutFee (B : Catalog n r N F) (j m : ℕ) :=
  10000*((1+width n r N+B.top.length)*(j+1)+(B.top.map B.atlas.weight).sum+m)

namespace Placed
variable (w : Placed h t j ps B)
include w

theorem top_count : B.top.length ≤ B.atlas.ring.length := by
  rw [w.fit.top,Atlas.maximal]
  exact (List.length_filter_le _ _).trans_eq w.fit.sound.perm.1.length_eq

theorem top_mass : (B.top.map B.atlas.weight).sum ≤ B.atlas.volume := by
  have nd : B.top.Nodup := by
    rw [w.fit.top,Atlas.maximal]
    exact (w.fit.sound.perm.1.symm.nodup w.fit.sound.nd).filter _
  rw [Atlas.volume,← List.sum_toFinset _ nd,← List.sum_toFinset _ w.fit.sound.nd]
  exact Finset.sum_le_sum_of_subset (fun _ m =>
    List.mem_toFinset.mpr (w.mem_top.mp (List.mem_toFinset.mp m)).1)

theorem layout_bound (ad : Admissible A) (size : N = 2*n+r) (lo : 2 ≤ j)
    (hi : j < longLayer r) (count : i ≤ 5*n) :
    layoutFee B j i ≤ 1000000*(n*r) := by
  have dim := UnitSearch.dim ad
  have mass : B.atlas.volume * j ≤ 14*(n*r) := by
    rw [w.fit.sound.volume_eq s Z]
    exact w.c.src.positive_volume_short size dim lo hi
  have full : B.top.length ≤ B.atlas.volume := w.top_count.trans w.fit.sound.length_le
  have small : j+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  have hr := ad.1
  have widthCap : (1+width n r N)*(j+1) ≤ 15*(n*r) :=
    (Nat.mul_le_mul (show 1+width n r N ≤ 15*n by unfold width; omega) small).trans_eq (by ring)
  have := Nat.mul_le_mul_left B.atlas.volume lo
  have total := w.top_mass
  have ht := (Nat.mul_le_mul_right j full).trans mass
  have nr := Nat.le_mul_of_pos_right n hr
  rw [layoutFee,Nat.add_mul (1+_),Nat.mul_add B.top.length]
  omega

end Placed
end UMP.UnitRoot
