import UMP.WallFoldPost
import UMP.WallMain

/-! # Actual dictionary updates in the folded run

A miss has zero wall cost. On a hit, the very cache carried out of the
charged scan is fed to the tiled root solver. The comparison program is
used only for its correctness and the older summands. -/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def fusedStep (T : Stored.Packed F s Z) (a : ℕ) : ((End F n r × Charge) × ℕ) × ℕ :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => (((⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,⟨a,0,0,0,0,0⟩),0),0)
  | .hit (t,ds) j _ _ =>
    let ps := ds.map Step2.pivot
    let walls := Static.Stream.Prune.integratedHit s Z t j ps
    let out := walls.1
    let p := (out.1.tiled seed hu ps).run
    let costs := out.1.charges seed hu ps
    let next := Stored.tiledExchange seed hu p.last p.active T
    (((⟨p,next.1,z.2,ds.length⟩,
      ⟨j,out.2,costs.1,costs.2,p.gains,next.2.1+next.2.2⟩),walls.2.1),walls.2.2)

theorem fusedStep_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := fusedStep seed hu T a
    z.1 = observed seed hu (foldGraph F n r) T a ∧
      z.1.2 ≤ 450*(n*r) ∧ z.2 ≤ 200000*(n*r) := by
  dsimp only [fusedStep,observed]
  cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have bound := Nat.le_add_right (2*n) r
    obtain ⟨eq,_,_,_⟩ := scheduleLog_open h good rd bound hit
    subst j
    obtain ⟨same,q,u⟩ := Static.Stream.Prune.integratedHit_spec h good bound hit lo hi
    refine ⟨?_,q,u⟩
    dsimp only [foldGraph]
    rw [← same]

def fusedLoop :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      ((Summary F n r × List Charge) × ℕ) × ℕ
  | 0,_,s,Z,T => (((⟨Carry.drive (r/2+1) s Z T,0,0,0,0⟩,[]),0),0)
  | f+1,a,_,_,T =>
    let first := fusedStep seed hu T a
    let rest := fusedLoop f (a+1) first.1.1.1.data
    (((rest.1.1.1.add first.1.1.1,first.1.1.2 :: rest.1.1.2),
      first.1.2+rest.1.2),first.2+rest.2)

theorem fusedLoop_spec (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (endAt : a+f ≤ longLayer r) :
    let z := fusedLoop seed hu f a T
    z.1 = surveyed seed hu (foldGraph F n r) f a T ∧
      z.1.2 ≤ f*(450*(n*r)) ∧ z.2 ≤ f*(200000*(n*r)) := by
  induction f generalizing a s Z with
  | zero => simp [fusedLoop,surveyed]
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec
      (OnWalls.provides seed hu (foldGraph_onWalls A) ad) h good rd lo hi
    obtain ⟨eq,vol,work⟩ := fusedStep_spec seed hu h good rd lo hi
    rw [← Logged.observe_fst,← (observe_eq seed hu
      (rule := install (foldGraph F n r))).1,← observed_eq seed hu (foldGraph F n r),← eq] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    obtain ⟨same,q,w⟩ := ih g update seg.ready (by omega) (by omega)
    rw [fusedLoop,surveyed]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [same,eq]
    · rw [Nat.succ_mul, Nat.add_comm (f*_)]
      exact Nat.add_le_add vol q
    · rw [Nat.succ_mul, Nat.add_comm (f*_)]
      exact Nat.add_le_add work w

end UMP.HI.Face.Stair.Logged.Compact
