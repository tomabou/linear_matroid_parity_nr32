import UMP.UnitRestoreShort
import UMP.UnitRestoreUniform

/-! # Scalar restoration over the complete short loop and the long suffix

The returned summary and charge list share the route produced in the
proof. The restoration term is read from each actual step and charged
against that step's gain interval; it does not rely on additionally
constructing a reference charge list.
-/
namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}
variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def scalarLoop :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      (((Summary F n r × List Charge) × ℕ) × ℕ) × ℕ
  | 0,_,s,Z,T =>
    let tail := Carry.scalarDrive seed hu (r/2+1) s Z T
    ((((⟨tail.1,0,0,0,0⟩,[]),0),35*tail.2.1),tail.2.2)
  | f+1,a,_,_,T =>
    let first := scalarStep seed hu T a
    let rest := scalarLoop f (a+1) first.1.1.1.data
    ((((rest.1.1.1.1.add first.1.1.1,first.1.1.2 :: rest.1.1.1.2),
      first.1.2+rest.1.1.2),first.2+rest.1.2),rest.2)

theorem scalarLoop_spec (rate : Rate seed hu B δ) (pos : 0 < B) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let z := scalarLoop seed hu f a T
    z.1.1.1.1.suffixRun.toSnapshot.valid A ∧
      z.1.1.2 ≤ f*(450*(n*r)) ∧ z.1.2 ≤ f*(354000*(n*r)) + 2660*(n*r)*r.sqrt ∧
      (z.2:ℝ) ≤ 13*Carry.longCost n r B δ ∧
      ∃ l, Route A s l z.1.1.1.1.suffixRun.last ∧ Account z.1.1.1.1 f (lengths s l) ∧
        Aligned n r (12*B+560) δ z.1.1.1.2 (lengths s l) l.length a f := by
  induction f generalizing a s Z with
  | zero =>
    have ae : a = longLayer r := by omega
    subst a
    obtain ⟨val,l,run,paid⟩ := stages_spec (f := 0)
      (OnWalls.provides seed hu (foldGraph_onWalls A) ad) h good rd lo size
    obtain ⟨same,le,amt⟩ := Carry.scalarDrive_spec seed hu rate pos ad h good rd
    simp only [scalarLoop,Nat.zero_mul,Nat.zero_add,same]
    exact ⟨val,le_rfl,(Nat.mul_le_mul_left 35 le).trans_eq (by ring),amt,
      l,run,paid,rfl,by simp,by simp⟩
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec
      (OnWalls.provides seed hu (foldGraph_onWalls A) ad) h good rd lo hi
    obtain ⟨eq,st,gains,bill,vol,work⟩ := scalarStep_spec seed hu rate pos hd ad h good rd lo hi
    rw [← eq] at one
    obtain ⟨tests,records,closed,g,update⟩ := one
    obtain ⟨_,_,_,visits,p,num,seg,idx⟩ := closed
    obtain ⟨val,q,w,cost,l,tail,paid,meter⟩ := ih g update seg.ready (by omega) (by omega)
    have prev := paid.prefixing (s := s) (p := p)
      (fun q le => by rw [idx,ite_eq_right (by omega)])
    rw [scalarLoop]
    dsimp only
    refine ⟨val,?_,?_,cost,_,seg.join tail,⟨congrArg Nat.succ paid.openings,?_,?_,?_,
      prev.calls,prev.probes⟩,?_⟩
    · rw [Nat.succ_mul, Nat.add_comm (f*_)]
      exact Nat.add_le_add vol q
    · rw [Nat.succ_mul, Nat.add_comm (f*_),Nat.add_assoc]
      exact Nat.add_le_add work w
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add tests prev.tests
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add records prev.records
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add visits prev.visits
    · rw [List.length_append,num,← gains]
      exact meter.prepend st bill (fun q => by rw [idx,gains])

theorem scalarLoop_repair (rate : Rate seed hu B δ) (pos : 0 < B) (hd : 0 ≤ δ)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let z := scalarLoop seed hu f a T
    Optimal A z.1.1.1.1.suffixRun.last ∧
      ((z.1.1.1.2.map Charge.repair).sum:ℝ) + z.2 ≤
        allowance n r (12*B+560) δ * (5*√(r:ℝ)*Cost.logFactor r) +
          13*Carry.longCost n r B δ := by
  obtain ⟨_,_,_,cost,l,path,_,audit⟩ := scalarLoop_spec seed hu rate pos hd ad h good rd lo size
  have len : l.length ≤ r := by have := path.capacity; omega
  exact ⟨path.optimal,add_le_add
    (audit.repair_bound ad.1 (by positivity) len (path.deficit (comparison A))) cost⟩

end UMP.HI.Face.Stair.Logged.Compact
