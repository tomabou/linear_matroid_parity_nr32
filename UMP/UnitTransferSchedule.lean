import UMP.UnitTransferWall
import UMP.UnitColumnSchedule

/-! # Simultaneous allowances for transfer tests and sparse forest rows -/
namespace UMP.UnitCost.Transfer
open UnitWall UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
open HI.Reverse.ExternalBuds Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r m N j : ℕ} {s : UMP.Selection n}
    (A : PairMatrix F r n) {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {p : ID n r N} {B : Catalog n r N F} {prev : Cache n r N F}
    {D : Bank n r N F}
open HI.PhaseLink.Reduced.Static.Stream

def serveTests (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  let m := (tickets B D p).length
  let l := (B.info p).room
  if l = 0 then (([],0),0) else
    let f := read B D p m
    let es := arcs B D p
    let M := matrix B D p f es
    let z := replace A B D p f es M
    let all := menuWith B D p m z.1 f es M
    (((List.range l).map all,z.1.price l),z.2)

theorem serve_spec (ph : (B.info p).start ≤ p.1) :
    let z := serveTests A B D p
    z.1 = serve B D p ∧ 5*z.2 ≤ (serve B D p).2 := by
  let f := read B D p (tickets B D p).length
  let es := arcs B D p
  obtain ⟨e,c⟩ := replace_spec A (D := D) ph f es (matrix B D p f es)
  dsimp only [serveTests,serve,serveM]
  split
  · exact ⟨rfl,le_rfl⟩
  · dsimp only [f,es] at e
    rw [e]
    exact ⟨rfl,c⟩

variable {k : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} (sol : Completed A s Z) (good : Stored.unpack T = fundamental sol)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here sol t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem schedule :
    let z := serveTests A B D p
    let l := (B.info p).room
    let m := (tickets B D p).length
    let raw := 1+visits B p+m+(arcs B D p).length+l*l
    z.1 = serve B D p ∧ 5*z.2 ≤ z.1.2 ∧
      ∃ fees : List ℕ, List.Forall₂ (Columns.Paid A B.atlas D l (2*m+2)) z.1.1 fees ∧
        5*z.2+fees.sum+99000*raw ≤ (installRows B D p).2 := by
  have ph : (B.info p).start ≤ p.1 := by
    rw [w.start,← w.stamp]
    exact (Records.Plan.recovery_layout sol good big hit w.cut w.ready
      (xs := []) (by simp) (Nat.zero_le _)).ph
  obtain ⟨e,c⟩ := serve_spec A (D := D) ph
  obtain ⟨fees,h,t⟩ := Columns.schedule A sol good big hit w
  dsimp only
  rw [e]
  exact ⟨rfl,c,fees,h,by omega⟩

end UMP.UnitCost.Transfer
