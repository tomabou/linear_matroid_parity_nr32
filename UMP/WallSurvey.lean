import UMP.WallBandsTrim

/-! # The phase reads its output and packet counts from one postorder run

The short-phase log includes zero when the wall procedure is skipped.
It records packet events separately from the older charge fields.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def observed (graph : Graphs F n r) (T : Stored.Packed F s Z) (a : ℕ) :
    (End F n r × Charge) × ℕ :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => ((⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,⟨a,0,0,0,0,0⟩),0)
  | .hit (t,ds) j _ _ =>
    let ps := ds.map Step2.pivot
    let walls := Static.Stream.Prune.survey s Z t j (graph s Z j t ps)
    let out := walls.1
    let p := (out.1.tiled seed hu ps).run
    let costs := out.1.charges seed hu ps
    let a := Stored.tiledExchange seed hu p.last p.active T
    ((⟨p,a.1,z.2,ds.length⟩,
      ⟨j,out.2,costs.1,costs.2,p.gains,a.2.1+a.2.2⟩),walls.2)

theorem observed_eq (graph : Graphs F n r) :
    (observed seed hu graph T a).1 = observe seed hu (install graph) T a := by
  simp only [observed,observe,install]
  cases (scheduleLog T (2*n+r) (a+1)).1 with
  | done z => rfl
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    dsimp only
    rw [Static.Stream.Prune.survey_eq]

theorem observed_le (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    (observed seed hu (sweepGraph F n r) T a).2 ≤ 450*(n*r) := by
  simp only [observed]
  cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z => exact Nat.zero_le _
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have bound := Nat.le_add_right (2*n) r
    obtain ⟨eq,_,_,_⟩ := scheduleLog_open h good rd bound hit
    subst j
    exact Static.Stream.Prune.sweepTrim_volume h good bound hit lo hi

def surveyed (graph : Graphs F n r) :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      (Summary F n r × List Charge) × ℕ
  | 0,_,s,Z,T => ((⟨Carry.drive (r/2+1) s Z T,0,0,0,0⟩,[]),0)
  | f+1,a,_,_,T =>
    let first := observed seed hu graph T a
    let rest := surveyed graph f (a+1) first.1.1.data
    ((rest.1.1.add first.1.1,first.1.2 :: rest.1.2),first.2+rest.2)

theorem surveyed_eq (graph : Graphs F n r) :
    (surveyed seed hu graph f a T).1 = monitored seed hu (install graph) f a T := by
  induction f generalizing a s Z with
  | zero => rfl
  | succ f ih =>
    rw [surveyed,monitored]
    dsimp only
    rw [observed_eq,ih]

theorem surveyed_le (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (endAt : a+f ≤ longLayer r) :
    (surveyed seed hu (sweepGraph F n r) f a T).2 ≤ f * (450*(n*r)) := by
  induction f generalizing a s Z with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec
      (OnWalls.provides seed hu (sweepGraph_onWalls A) ad) h good rd lo hi
    rw [← Logged.observe_fst,← (observe_eq seed hu
      (rule := install (sweepGraph F n r))).1,← observed_eq seed hu (sweepGraph F n r)] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    have next := ih g update seg.ready (by omega) (by omega)
    rw [surveyed,Nat.succ_mul f]
    exact le_trans (Nat.add_le_add (observed_le seed hu h good rd lo hi) next)
      (Nat.add_comm _ _).le

end UMP.HI.Face.Stair.Logged.Compact
