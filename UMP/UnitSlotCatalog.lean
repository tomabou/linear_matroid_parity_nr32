import UMP.UnitSlotFill
import UMP.UnitCatalog

/-! # Materializing edge targets, wall records and child lists -/
namespace UMP.UnitWall.Packed
open UnitSearch HI HI.Config HI.PhaseLink HI.PhaseLink.Reduced
open UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K X F : Type} {n r N : ℕ}

def mates : List (Site n r N × Site n r N) →
    (place n r N).Store (Option (Site n r N))
  | [] => (place n r N).blank none
  | (x,y)::l => (place n r N).set (mates l) x (some y)

theorem mates_eq (l : List (Site n r N × Site n r N)) :
    (place n r N).get none (mates l) = Atlas.buddy l := by
  induction l with
  | nil => rw [mates,Range.get_blank]; rfl
  | cons u l ih =>
    obtain ⟨x,y⟩ := u
    rw [mates,Range.get_set _ _ _ _ _ (place_fit x),ih,Atlas.buddy]

variable (a : Atlas (Site n r N))

theorem parent_fit (x k : Slot (Site n r N)) (e : a.parent x = some k) :
    (slots a).Fits k := by
  unfold Atlas.parent at e
  cases h : (a.members x).head? with
  | none => simp [h] at e
  | some z =>
    simp only [h,Option.bind_some] at e
    have m := List.head?_eq_some_iff.mp e
    obtain ⟨l,d⟩ := m
    have u : k ∈ a.later x z := d.symm ▸ List.mem_cons_self
    obtain ⟨i,mi,c⟩ := List.mem_filterMap.mp (List.mem_filter.mp u).1
    exact fits ((Atlas.chosen.mp c).1 ▸ List.mem_range.mp mi)

variable [Zero F] (base : Site n r N → Bool) (d : Desk (Site n r N))
    (R : ReducedData (Site n r N) F)

def create : Catalog n r N F :=
  let f := (place n r N).get none (mates R.edges)
  let level := Atlas.price d a.rows.size
  let I := column (slots a) (Info.nil n r N) (record a base level f) a.ring
  let L := a.schedule
  let children := (slots a).get [] (group (slots a) a.parent L)
  ⟨a,base,level,a.lookup d R.grid,I,children,L,L.filter (fun p => (a.parent p).isNone),f⟩

theorem create_eq : create a base d R = describe a base d R := by
  simp only [create,describe,mates_eq,column_eq _ _ _ _ (fun _ h => ring_fit h),
    group_eq _ _ _ (parent_fit a)]

end UMP.UnitWall.Packed
