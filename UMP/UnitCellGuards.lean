import UMP.UnitCellMark

/-!
# The masks in grow, shrink and reverse

In a merge the cost is linear in the number of arriving names,
irrespective of the number of vertices in their blocks. The equality
with the actual condition is on all sites, including unused addresses.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable (c : Config (Site n r N)) (p : Desk (Site n r N))
    (x y : Site n r N) (arms : Arms (Site n r N))

def ends (d : Step2 (Site n r N)) :=
  Condition.ends (wallID y) (wallID (c.mate y)) (wallID d.bud) (wallID d.tip)

theorem immediate :
    let d := p.make c x y (c.pair y)
    Flags (ends c y d) d.inside := by
  intro d z
  apply Bool.eq_iff_iff.mpr
  simp [ends,Condition.test,wallID_inj.eq_iff,d,Desk.make,Config.pair]

def names (v : Array Bool) (d : Step2 (Site n r N)) :=
  Condition.groups (Bins.columns p) v (wallID d.bud) (wallID d.tip)

theorem joined {u : Array Bool} (h : Clear n r N u) :
    let d := p.make c x y (arms.mask p.dir.name)
    let l := arms.groups p.dir.name
    let t := paint A true u l
    let z := paint A false t.1 l
    Flags (names p t.1 d) d.inside ∧ Clear n r N z.1 ∧ t.2+z.2 ≤ 36+34*arms.arr.length := by
  obtain ⟨ok,clean,cost⟩ := cycle A (arms.groups p.dir.name) h
  refine ⟨?_,clean,?_⟩
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp [names,Condition.test,Bins.name_eq,ok,Desk.make,Arms.mask,wallID_inj.eq_iff]
  · have l : (arms.groups p.dir.name).length ≤ 1+arms.arr.length := by
      unfold Arms.groups; split <;> simp
    omega

theorem reverse (d : Step2 (Site n r N)) :
    Flags .off (thin (d,x)).1.inside := by intro i; rfl

end UMP.UnitCost.ProbeCell
