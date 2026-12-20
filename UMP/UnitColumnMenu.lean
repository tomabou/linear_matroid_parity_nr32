import UMP.UnitColumnTrail

/-! # All plans in the menu have short pointer walks -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}


theorem history_len (m : ℕ) :
    (histories B D p m).front.tape.history.length = (B.info p).room+1 := by
  dsimp only [histories,UnitWall.sheets,descend]
  exact (drive_width _ _ _ _ _ _).1

theorem menu_short (lo : (B.info p).start ≤ p.1) (lt : i < (B.info p).room) (m : ℕ) :
    let z := histories B D p m
    Short (B.info p).room (menu B D p m z i) := by
  intro z
  have b (k) : ((parents z.front.tape.history).drop k).length ≤ (B.info p).room+1 := by
    rw [List.length_drop,parents,List.length_map]
    exact (Nat.sub_le _ _).trans (history_len _).le
  dsimp only [menu,menuWith]
  split
  · exact low_limit _ _ _ _ (b _)
  exact high_limit _ _ _ _ _ _ _ _ _ (b _) (by omega)

theorem served_short (lo : (B.info p).start ≤ p.1) (mg : g ∈ (serve B D p).1) :
    Short (B.info p).room g := by
  rw [serve,serveM_eq] at mg
  dsimp only at mg
  split at mg
  · contradiction
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mg
  exact menu_short lo (List.mem_range.mp mi) _

end UMP.UnitCost.Columns
