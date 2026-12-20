import UMP.UnitColumnTicket
import UMP.UnitRowCharge

/-! # One budget for all sparse columns and forest rows at a valid wall -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}

open HI.Reverse HI.Reverse.Heads HI.Reverse.ExternalBuds Dictionary Augment Cover
variable {s : Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {prev : Cache n r N F} {k j : ℕ}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))} {u y : Node n r N}
variable (sol : Completed A s Z) (good : Stored.unpack T = fundamental sol)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here sol t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem served :
    let l := (B.info p).room
    let m := (tickets B D p).length
    let gs := (serve B D p).1
    ∃ fees : List ℕ, List.Forall₂ (Paid A B.atlas D l (2*m+2)) gs fees ∧
      fees.sum ≤ (harvest D l gs).2 + 100*((arcs B D p).length+l) := by
  intro l m gs
  have all (g) (mg : g ∈ gs) :
      Bounded D l g ∧ DirectIndex.Traces.Allowed B.atlas D g :=
    ⟨bounded A sol good big hit w mg,fun e _ x mx => w.allowed (w.safe mg e x mx)⟩
  have cost : (harvest D l gs).2 = (gs.map (fun g => (g.solve D l).2)).sum := by
    simp only [harvest,List.map_map,Function.comp_def]
  rw [cost]
  simp only [gs,serve,serveM_eq] at all ⊢
  split
  · exact ⟨[],.nil,Nat.zero_le _⟩
  next nz =>
    rw [ite_eq_right nz] at all
    obtain ⟨fees,ok,bd⟩ := invoice A (q := allot B D p)
      (fun i _ => generated B D p m i) all
    refine ⟨fees,ok,bd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    exact allot_le B D p

/-- Keep the entire separate history charge, and 99,000 of the 100,000
scalar units per raw record for the other setup and layout operations. -/
theorem schedule :
    let l := (B.info p).room
    let m := (tickets B D p).length
    let z := serve B D p
    let raw := 1+visits B p+m+(arcs B D p).length+l*l
    ∃ fees : List ℕ, List.Forall₂ (Paid A B.atlas D l (2*m+2)) z.1 fees ∧
      z.2 + fees.sum + 99000*raw ≤ (installRows B D p).2 := by
  obtain ⟨fees,s,c⟩ := served A sol good big hit w
  intro l m z raw
  have le : (B.info p).room ≤ (B.info p).room*(B.info p).room := by
    rw [← pow_two]
    exact Nat.le_self_pow (by decide) _
  refine ⟨fees,s,?_⟩
  dsimp only [raw,m,z,l,installRows]
  omega

end UMP.UnitCost.Columns
