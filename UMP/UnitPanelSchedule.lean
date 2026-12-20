import UMP.UnitPanelRun

/-!
# Joint bound for a wall with a physical numerical directory

Charge it before the history sweeps, then retain the whole history
allowance, which covers the expanded transfer at least five times. The terminal row
certificates have their own disjoint charge.
-/
namespace UMP.UnitCost.Panel
open UnitWall UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
open HI.Reverse.ExternalBuds Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r m N j : ℕ} {s : UMP.Selection n}
    (A : PairMatrix F r n) {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {p : ID n r N} {B : Catalog n r N F} {prev : Cache n r N F}
    {D : Bank n r N F}
open HI.PhaseLink.Reduced.Static.Stream Sparse

variable {k : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} (sol : Completed A s Z) (good : Stored.unpack T = fundamental sol)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here sol t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem schedule (b : Buffers ℕ) (room : Room (arcs B D p) b) :
    let z := run A B D p b
    let l := (B.info p).room
    let m := (tickets B D p).length
    let raw := 1+visits B p+m+(arcs B D p).length+l*l
    z.1.1 = serve B D p ∧ 5*z.1.2 ≤ z.1.1.2 ∧
      ∃ fees : List ℕ, List.Forall₂ (Columns.Paid A B.atlas D l (2*m+2)) z.1.1.1 fees ∧
        z.2+z.1.1.2+fees.sum+94000*raw ≤ (installRows B D p).2 := by
  obtain ⟨e,f⟩ := run_spec A B D p b room
  obtain ⟨u,v,_⟩ := Transfer.schedule A sol good big hit w
  obtain ⟨fees,g,c⟩ := Columns.schedule A sol good big hit w
  dsimp only
  rw [e]
  refine ⟨u,v,fees,?_⟩
  rw [u]
  exact ⟨g,by omega⟩

end UMP.UnitCost.Panel
