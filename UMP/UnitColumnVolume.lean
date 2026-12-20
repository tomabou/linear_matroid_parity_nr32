import UMP.UnitColumnHigh

/-! # Total stores over all grades of one menu -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}

open Finset

theorem front_domain (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (m l i : ℕ) :
    let z := histories B D p m
    (((z.left l i).headD []).length) ≤ 2*m+2 := by
  intro z
  have lim : ∀ ls ∈ z.front.tape.history, ls.length ≤ 2*m+2 := by
    dsimp only [z,histories,UnitWall.sheets,descend]
    exact (drive_width _ _ _ _ _ _).2
  cases eq : z.left l i with
  | nil => exact Nat.zero_le _
  | cons a t =>
    have m : a ∈ z.left l i := eq.symm ▸ List.mem_cons_self
    exact lim a (List.mem_of_mem_drop m)

def allot (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (i : ℕ) :=
  (entryBin B p (B.info p).room (arcs B D p) i).length+1

theorem generated (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (m i : ℕ) :
    let g := menu B D p m (histories B D p m) i
    Generated g.col (2*m+2) (allot B D p i) := by
  let P := fun g : Graph n r N F => Generated g.col (2*m+2) (allot B D p i)
  change P (menu B D p m (histories B D p m) i)
  dsimp only [menu,menuWith]
  split
  · exact initial_data _ _ _
  exact high_writes _ _ _ _ _ _ _ _ (front_domain B D p m _ _)

omit [Field F] [DecidableEq F] in
theorem allot_le (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :
    (∑ i ∈ range (B.info p).room, allot B D p i) ≤
      (arcs B D p).length + (B.info p).room := by
  simp only [allot,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right (Bands.Buckets.total _ _ _) _

end UMP.UnitCost.Columns
