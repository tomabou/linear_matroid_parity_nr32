import UMP.CostCursorPass
import UMP.CostSetsPackExchange
import UMP.CostHIPass
import UMP.WallFoldMain
import UMP.CostHIScalar
import UMP.HIUndoRoot

/-! # A single online scan for short phases

The search produces both the stop and the sparse undo heads. Its reduced
table is passed on to the entire wall sweep, including the root. The
additional events cover sparse lane traversal and edits, and freezing.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
open Static.Packet Static.Stream.Prune
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {T : Stored.Packed F s Z} {t : State (Name n r) F}
    {ds : List (Step2 (Name n r))} {x y : Name n r}

variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def onlineStep (T : Stored.Packed F s Z) (a : ℕ) : ((End F n r × Charge) × ℕ) × ℕ :=
  let recs := Heads.Cells.recorded T (2*n+r) (a+1)
  let u := recs.1
  let z := u.1
  let work := u.2
  match z.1 with
  | .done (_,ds) => (((⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,⟨a,0,0,0,0,0⟩),0),work)
  | .hit (t,ds) j _ _ =>
    let ready := Heads.Cells.freezeRun s Z t j recs.2
    let walls := frozenHit s Z t j ready.1
    let out := walls.1
    let compared := out.1.frozenCompared seed hu ready.1
    let p := compared.1
    let costs := out.1.frozenCharges seed hu ready.1
    let scanned := Stored.packedExchange seed hu p.last p.active T
    let next := scanned.1
    (((⟨p,next.1,z.2,ds.length⟩,
      ⟨j,out.2,costs.1,costs.2,p.gains,next.2.1+next.2.2⟩),walls.2.1),walls.2.2+work+ready.2+scanned.2+compared.2)

theorem onlineStep_spec (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := onlineStep seed hu T a
    z.1 = observed seed hu (foldGraph F n r) T a ∧
      z.1.2 ≤ 450*(n*r) ∧ z.2 ≤ 354000*(n*r) := by
  dsimp only [onlineStep,observed]
  obtain ⟨sameLog,heads,searchFee,_⟩ := Heads.Cells.recorded_spec h good ad.1 (Nat.le_add_right (2*n) r) (a+1)
  rw [sameLog,heads]
  cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z =>
    obtain ⟨t,ds⟩ := z
    dsimp only
    exact ⟨rfl,Nat.zero_le _,by omega⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have bound := Nat.le_add_right (2*n) r
    obtain ⟨eq,_,_,_⟩ := scheduleLog_open h good rd bound hit
    subst j
    obtain ⟨same,q,u⟩ := integratedHit_spec h good bound hit lo hi
    obtain ⟨sameFreeze,fee⟩ := Heads.fastFreeze_spec ad h good rfl lo hi hit
    obtain ⟨tableEq,scalarFee⟩ := Heads.Cells.freezeRun_spec s Z t a
      (Heads.Online.search T (2*n+r) (a+1)).1.state.1.2
    dsimp only
    rw [tableEq,sameFreeze,frozenHit_eq,WallOutput.frozenCompared_eq,WallOutput.frozenTiled_eq,
      WallOutput.frozenCharges_eq]
    let walls := integratedHit s Z t a (ds.map Step2.pivot)
    let p := (walls.1.1.tiled seed hu (ds.map Step2.pivot)).run
    have localOK : walls.1.1.Local (ds.map Step2.pivot) := by
      have eqout := congrArg (fun z => z.1.1) same
      change walls.1.1 = _ at eqout
      rw [eqout,survey_eq,(Static.compactOutput_eq _).1]
      exact (foldGraph_onWalls A lo hi h good rd hit).local_output
    have compared := WallOutput.Local.frozenCompared_le seed hu h good bound hit ad localOK
    unfold walls at compared
    have finished : Completed A p.last p.active := by
      have one := compressedPhase_spec
        (OnWalls.provides seed hu (foldGraph_onWalls A) ad) h good rd lo hi
      rw [← Logged.observe_fst,← (observe_eq seed hu
        (rule := install (foldGraph F n r))).1,← observed_eq seed hu (foldGraph F n r)] at one
      dsimp only [observed] at one
      rw [hit] at one
      dsimp only [foldGraph] at one
      rw [← same] at one
      exact one.2.2.2.choose
    have ex := Stored.packedExchange_eq seed hu p.last p.active T
    have scanned := Stored.packedExchange_le seed hu ad h finished T
    rw [show 400*(2*n)*r = 800*(n*r) by ring] at scanned
    unfold p walls at ex scanned
    rw [ex]
    refine ⟨?_,q,by omega⟩
    dsimp only [foldGraph]
    rw [← same]

end UMP.HI.Face.Stair.Logged.Compact
