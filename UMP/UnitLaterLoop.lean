import UMP.UnitLaterStep
import UMP.UnitLaterSum

/-! # Agreement and accumulated cost through the long-path suffix -/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)
open HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static.Stream.Prune
open HI.Face.Stair.Logged.Compact

def terminal (m n r : ℕ) := 10 + unitFee n r m * (r.sqrt + 1)

noncomputable def budget (C δ : ℝ) (m n r : ℕ) (l : List Charge) (z : ℕ) : ℝ :=
  terminal m n r + ceilingFee C δ n r * multipliers l + widthFee m n r * l.length +
    (((l.map Charge.repair).sum:ℝ) + z)

theorem combine {p : Charge} {l : List Charge} {b x z : ℕ}
    (single : (x:ℝ) ≤ ceilingFee C δ n r * UnitBand.multiple p.gains + p.repair + widthFee m n r)
    (rest : (b:ℝ) ≤ budget C δ m n r l z) :
    (↑(x+b):ℝ) ≤ budget C δ m n r (p::l) z := by
  rw [Nat.cast_add]
  apply (add_le_add single rest).trans_eq
  simp only [budget,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,multipliers]
  ring

theorem loop_spec (rate : Rate seed hq C δ) (pos : 0 < C) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let p := loop seed hq f a T
    let z := scalarLoop seed hq f a T
    p.1 = z.1.1.1.1.suffixRun.last ∧
    (p.2:ℝ) ≤ budget C δ m n r z.1.1.1.2 z.2 := by
  induction f generalizing a s Z with
  | zero =>
    have last : a = longLayer r := by omega
    subst a
    obtain ⟨same,le⟩ := suffix_le seed hq ad h good cap rd
    refine ⟨same,?_⟩
    simp only [loop,scalarLoop,budget,multipliers,List.map_nil,List.sum_nil,List.length_nil,
      Nat.cast_zero,zero_add,mul_zero,add_zero,← Nat.cast_add,Nat.cast_le,terminal]
    exact le
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec
      (OnWalls.provides seed hq (foldGraph_onWalls A) ad) h good rd lo hi
    obtain ⟨eq,_⟩ := scalarStep_spec seed hq rate pos hd ad h good rd lo hi
    rw [← eq] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    obtain ⟨first,bill⟩ := turn_spec seed hq rate pos ad h good cap rd lo hi
    obtain ⟨sel,more⟩ := ih g update seg.ready (by omega) (by omega)
    rw [loop,scalarLoop]
    dsimp only
    rw [first]
    exact ⟨sel,combine bill more⟩

end UMP.UnitLater
