import UMP.UnitRestoreRounds
import UMP.CostHIStep

/-! # Actual scalar exchange in a short phase

The restoration cost goes into `repair`. Only the auxiliary search,
freeze and comparison counters remain in the final component.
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

def scalarStep (T : Stored.Packed F s Z) (a : ℕ) : ((End F n r × Charge) × ℕ) × ℕ :=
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
    let next := UnitRestore.exchange seed hu p.last p.active T
    (((⟨p,next.1,z.2,ds.length⟩,
      ⟨j,out.2,costs.1,costs.2,p.gains,next.2⟩),walls.2.1),walls.2.2+work+ready.2+compared.2)

theorem scalarStep_ref (T : Stored.Packed F s Z) (a : ℕ) :
    let z := scalarStep seed hu T a
    let y := onlineStep seed hu T a
    z.1.1.1 = y.1.1.1 ∧ z.1.1.2 = {y.1.1.2 with repair := z.1.1.2.repair} ∧
      z.1.2 = y.1.2 ∧ z.2 ≤ y.2 ∧
      z.1.1.2.repair ≤ (UnitRestore.exchange seed hu z.1.1.1.last z.1.1.1.active T).2 := by
  simp only [scalarStep,onlineStep]
  cases (Heads.Cells.recorded T (2*n+r) (a+1)).1.1.1 with
  | done z => exact ⟨rfl,rfl,rfl,le_rfl,Nat.zero_le _⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    dsimp only
    rw [UnitRestore.exchange_eq]
    exact ⟨rfl,rfl,rfl,Nat.add_le_add_right (Nat.le_add_right _ _) _,le_rfl⟩

variable {B δ : ℝ}

theorem scalarStep_spec (rate : Rate seed hu B δ) (pos : 0 < B) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := scalarStep seed hu T a
    let rule := install (foldGraph F n r)
    z.1.1.1 = compressedPhase (assemble seed hu (guard rule)) T a ∧
     z.1.1.2.layer = a ∧ z.1.1.2.gains = z.1.1.1.gains ∧
     z.1.1.2.within n r (12*B+560) δ ∧ z.1.2 ≤ 450*(n*r) ∧ z.2 ≤ 354000*(n*r) := by
  let z := scalarStep seed hu T a
  let rule := install (foldGraph F n r)
  let u := Logged.observe seed hu (guard rule) T a
  obtain ⟨eq,fee,ev,ew,er⟩ := scalarStep_ref seed hu T a
  obtain ⟨same,vol,le⟩ := onlineStep_spec seed hu ad h good rd lo hi
  rw [same,observed_eq] at eq fee
  obtain ⟨step,smaller,info⟩ := observe_eq (T := T) (a := a) (rule := rule) seed hu
  have out : z.1.1.1 = compressedPhase (assemble seed hu (guard rule)) T a :=
    eq.trans (step.trans (Logged.observe_fst _ _ _ _ _))
  change z.1.1.1 = (observe seed hu rule T a).1 at eq
  have record : z.1.1.2 = {{u.2 with slots := (observe seed hu rule T a).2.slots} with repair := z.1.1.2.repair} := by
    change z.1.1.2 = {(observe seed hu rule T a).2 with repair := z.1.1.2.repair} at fee
    rw [fee,info]
  have source : OnWalls A (guard rule) := foldGraph_onWalls A
  have raised : Rate seed hu (12*B+560) δ := by
    intro a b c r ha hb hsq X Y
    apply (rate a b c r ha hb hsq X Y).trans
    unfold Cost.shape
    gcongr
    linarith
  obtain ⟨st,gains,bill⟩ := Logged.observe_spec seed hu raised (by positivity)
    source ad h good rd lo hi
  have stage : z.1.1.2.layer = a := by rw [record]; exact st
  have gain : z.1.1.2.gains = z.1.1.1.gains := by
    rw [record,eq,step]
    exact gains
  refine ⟨out,stage,gain,?_,ev.trans_le vol,ew.trans le⟩
  have one := compressedPhase_spec (OnWalls.provides seed hu source ad) h good rd lo hi
  rw [← out] at one
  obtain ⟨_,_,closed,g,_⟩ := one
  have repair := exchange_allowance seed hu rate pos hd ad h T closed g
  have re : (z.1.1.2.repair:ℝ) ≤ allowance n r (12*B+560) δ *
      (1+2*(↑(2*z.1.1.2.layer+1:ℕ):ℝ)*z.1.1.2.gains/√(r:ℝ)) := by
    rw [stage,gain]
    exact (Nat.cast_le.mpr er).trans repair
  change z.1.1.2.within _ _ _ _
  refine ⟨?_,?_,?_,?_,re⟩ <;> rw [record]
  · exact bill.1
  · exact smaller.trans bill.2.1
  · exact bill.2.2.1
  · exact bill.2.2.2.1

end UMP.HI.Face.Stair.Logged.Compact
