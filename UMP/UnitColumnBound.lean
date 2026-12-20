import UMP.UnitColumnMenu
import UMP.UnitColumnSolve
import UMP.UnitRowPack

/-! # No length premise remains for a wall reached in a search -/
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

theorem bounded (mg : g ∈ (serve B D p).1) : Bounded D (B.info p).room g := by
  let H := B.atlas.set p
  let f := explain s Z t j H prev B.atlas D
  have lo : (B.info p).start ≤ p.1 := by
    rw [w.start,← w.stamp]
    have sub : ∀ x ∈ Records.table s Z t j H prev, x ∈ Records.table s Z t j H prev :=
      fun _ z => z
    exact (Records.Plan.recovery_layout sol good big hit w.cut w.ready sub le_rfl).ph
  have sh := served_short lo mg
  have m := List.mem_map_of_mem (f := fun g : Graph n r N F => g.display f) mg
  dsimp only [f,H] at m
  rw [w.served_eq sol good big hit,Prune.batch] at m
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
  have lim := List.mem_range.mp mi
  have rep : (g.display f).Represents s Z t j (ds.map Step2.pivot) H prev (i+1) := by
    rw [← eq]
    exact Join.foldSweep_models sol good big hit _ w.cut _ w.ready (i+1) (Nat.succ_pos _) lim
  intro e me
  refine ⟨sh e,?_⟩
  rw [(g.picked j s Z t H f).1] at me
  obtain ⟨ls,_⟩ := realized rep me
  have n := (w.unpack_spec (w.safe mg e) ls).2.2
  rw [n,w.room]
  exact lim

end UMP.UnitCost.Columns
