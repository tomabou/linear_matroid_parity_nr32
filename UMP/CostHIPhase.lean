import UMP.CostHIStep
import UMP.CostLong

/-! # Composition of the online short phases and tiled long suffix

The last output is the sum of long restoration costs, propagated
without reevaluating the short prefix or constructing a second route.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def onlineLoop :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      (((Summary F n r × List Charge) × ℕ) × ℕ) × ℕ
  | 0,_,s,Z,T =>
    let tail := Carry.tiledDrive seed hu (r/2+1) s Z T
    ((((⟨tail.1,0,0,0,0⟩,[]),0),35*tail.2.1),tail.2.2)
  | f+1,a,_,_,T =>
    let first := onlineStep seed hu T a
    let rest := onlineLoop f (a+1) first.1.1.1.data
    ((((rest.1.1.1.1.add first.1.1.1,first.1.1.2 :: rest.1.1.1.2),
      first.1.2+rest.1.1.2),first.2+rest.1.2),rest.2)

theorem onlineLoop_spec (rate : Rate seed hu B δ) (pos : 0 < B) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (endAt : a+f = longLayer r) :
    let z := onlineLoop seed hu f a T
    z.1.1 = surveyed seed hu (foldGraph F n r) f a T ∧
      z.1.1.2 ≤ f*(450*(n*r)) ∧ z.1.2 ≤ f*(354000*(n*r)) + 2660*(n*r)*r.sqrt ∧
      (z.2:ℝ) ≤ Carry.longCost n r B δ := by
  induction f generalizing a s Z with
  | zero =>
    have eq : a = longLayer r := by omega
    subst a
    obtain ⟨same,le,amt⟩ := Carry.tiledDrive_spec seed hu rate pos ad h good rd
    simp only [onlineLoop,surveyed,Nat.zero_mul,Nat.zero_add,same]
    refine ⟨True.intro,le_rfl,?_,amt⟩
    exact (Nat.mul_le_mul_left 35 le).trans_eq (by ring)
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec
      (OnWalls.provides seed hu (foldGraph_onWalls A) ad) h good rd lo hi
    obtain ⟨eq,vol,work⟩ := onlineStep_spec seed hu ad h good rd lo hi
    rw [← Logged.observe_fst,← (observe_eq seed hu
      (rule := install (foldGraph F n r))).1,← observed_eq seed hu (foldGraph F n r),← eq] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    obtain ⟨same,q,w,cost⟩ := ih g update seg.ready (by omega) (by omega)
    rw [onlineLoop,surveyed]
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · rw [same,eq]
    · rw [Nat.succ_mul, Nat.add_comm (f*_)]
      exact Nat.add_le_add vol q
    · rw [Nat.succ_mul, Nat.add_comm (f*_),Nat.add_assoc]
      exact Nat.add_le_add work w
    · exact cost

end UMP.HI.Face.Stair.Logged.Compact
