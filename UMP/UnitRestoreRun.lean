import UMP.UnitRestoreAll
import UMP.UnitHICharge

/-! # One pass with no replay of the wall sweep to compute charges

The runner emits only the selected set, the actual repair cost and
the measured fork-exit cost. Bounds for the wall, scan and comparator
counters in scalarLoop are ghost facts. They are not scalar prices.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
open Static.Packet Static.Stream.Prune Meter.Augmented
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ}
    {s : UMP.Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {T : Stored.Packed F s Z} {B δ : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def suffix : ℕ → {s : UMP.Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
    UMP.Selection n × ℕ × ℕ
  | 0,s,_,_ => (s,0,0)
  | f+1,s,Z,T =>
    let z := UnitCost.HIFork.schedule T (r/2)
    match (erasure z.1.1).1 with
    | .done _ => (s,0,z.2)
    | .hit t _ x y =>
      let d := Carry.decode s Z t x y
      let c := UnitRestore.exchange seed hu d.1.1 d.1.2 T
      let rest := suffix f c.1
      (rest.1,d.2+c.2+rest.2.1,z.2+rest.2.2)

private theorem suffix_eq (f : ℕ) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) :
    let p := suffix seed hu f T
    let z := Carry.scalarDrive seed hu f s Z T
    p.1 = z.1.last ∧ p.2.1 = z.2.2 ∧ p.2.2 ≤ f*(11424*n) := by
  induction f generalizing s Z with
  | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | succ f ih =>
    have bound := Nat.le_add_right (2*n) r
    obtain ⟨same,bill⟩ := UnitCost.HIFork.schedule_eq ad h good (r/2)
    obtain ⟨eq,_,_⟩ := Heads.Online.schedule_spec h good ad.1 bound (r/2)
    have scan : erasure (Heads.Online.schedule T (2*n+r) (r/2)).1 = schedule T (2*n+r) (r/2) :=
      (congrArg erasure eq).trans (scheduleLog_spec _ _ _).1
    rw [suffix,Carry.scalarDrive]
    dsimp only
    rw [same,scan,Nat.succ_mul f (11424*n),Nat.add_comm (f*(11424*n)) (11424*n)]
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t => exact ⟨rfl,rfl,bill.trans (Nat.le_add_right _ _)⟩
    | hit t j x y =>
      obtain ⟨_,g,update⟩ := Carry.schedule_hit h good bound hit
      have next : Stored.unpack (UnitRestore.exchange seed hu _ _ T).1 = fundamental g := by
        rw [UnitRestore.exchange_eq seed hu _ _ T,Stored.packedExchange_eq seed hu _ _ T,Stored.tiledExchange_eq]
        exact update
      dsimp only
      rw [Carry.decode_eq]
      obtain ⟨first,repair,forks⟩ := ih g next
      exact ⟨first,by rw [repair],Nat.add_le_add bill forks⟩

def runStep (T : Stored.Packed F s Z) (a : ℕ) : End F n r × ℕ × ℕ :=
  let recs := UnitCost.HIFork.recorded T (a+1)
  let z := recs.1.1.1
  match z.1 with
  | .done (_,ds) => (⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,0,recs.2)
  | .hit (t,ds) j _ _ =>
    let ready := Heads.Cells.freezeRun s Z t j recs.1.2
    let walls := frozenHit s Z t j ready.1
    let p := (walls.1.1.frozenCompared seed hu ready.1).1
    let next := UnitRestore.exchange seed hu p.last p.active T
    (⟨p,next.1,z.2,ds.length⟩,next.2,recs.2)

private theorem runStep_eq (a : ℕ) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) :
    let p := runStep seed hu T a
    let z := scalarStep seed hu T a
    p.1 = z.1.1.1 ∧ p.2.1 = z.1.1.2.repair ∧ p.2.2 ≤ 11424*n := by
  obtain ⟨same,bill⟩ := UnitCost.HIFork.recorded_eq ad h good (a+1)
  dsimp only [runStep,scalarStep]
  rw [same]
  cases (Heads.Cells.recorded T (2*n+r) (a+1)).1.1.1 with
  | done z => exact ⟨rfl,rfl,bill⟩
  | hit z j x y => obtain ⟨t,ds⟩ := z; dsimp only; exact ⟨Eq.refl _,Eq.refl _,bill⟩

def scalarRun :
    ℕ → ℕ → {s : UMP.Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      UMP.Selection n × ℕ × ℕ
  | 0,_,_,_,T => suffix seed hu (r/2+1) T
  | f+1,a,_,_,T =>
    let first := runStep seed hu T a
    let rest := scalarRun f (a+1) first.1.data
    (rest.1,first.2.1+rest.2.1,first.2.2+rest.2.2)

theorem scalarRun_spec (rate : Rate seed hu B δ) (pos : 0 < B) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let p := scalarRun seed hu f a T
    let z := scalarLoop seed hu f a T
    p.1 = z.1.1.1.1.suffixRun.last ∧ p.2.1 = (z.1.1.1.2.map Charge.repair).sum + z.2 ∧
      p.2.2 ≤ (f+(r/2+1))*(11424*n) := by
  induction f generalizing a s Z with
  | zero =>
    simp only [scalarRun,scalarLoop,List.map_nil,List.sum_nil,Nat.zero_add]
    exact suffix_eq seed hu _ ad h good
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec (OnWalls.provides seed hu (foldGraph_onWalls A) ad)
      h good rd lo hi
    obtain ⟨eq,_⟩ := scalarStep_spec seed hu rate pos hd ad h good rd lo hi
    rw [← eq] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    obtain ⟨first,amt,forks⟩ := runStep_eq seed hu a ad h good
    obtain ⟨sel,price,more⟩ := ih g update seg.ready (by omega) (by omega)
    rw [scalarRun,scalarLoop]
    dsimp only
    rw [first,amt,price,List.map_cons,List.sum_cons,Nat.add_assoc _ _ (scalarLoop seed hu f (a+1) _).2]
    refine ⟨sel,rfl,?_⟩
    rw [Nat.succ_add f (r/2+1),Nat.succ_mul (f+(r/2+1)) (11424*n),Nat.add_comm ((f+(r/2+1))*(11424*n)) (11424*n)]
    exact Nat.add_le_add forks more

end UMP.HI.Face.Stair.Logged.Compact
