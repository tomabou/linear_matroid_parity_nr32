import UMP.UnitRowCharge

/-! # A simultaneous bound on child scans over the whole schedule -/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}

def scanRows (B : Catalog n r N F) (p : ID n r N) := 1+(B.info p).cap

namespace Fits
variable (fit : Fits B s Z t j ps)
include fit

theorem order_eq (c : Contacts h t j ps) :
    B.order.map B.atlas.set = scheduleWalls (cuts s Z t j) := by
  rw [fit.order,fit.sound.full c]

theorem member : p ∈ B.order ↔ p ∈ B.atlas.ring := by
  rw [fit.order,fit.sound.scheduled]

theorem child_of (m : q ∈ B.children p) :
    q ∈ B.atlas.ring ∧ B.atlas.parent q = some p := by
  rw [fit.kids] at m
  exact fit.sound.member_child.mp m

theorem once (c : Contacts h t j ps) : (B.order.flatMap B.children).Nodup := by
  apply List.nodup_flatMap.mpr
  have nd := List.Nodup.of_map B.atlas.set ((fit.order_eq c).symm ▸
    (schedule_spec (cuts s Z t j)).2.1 : (B.order.map B.atlas.set).Nodup)
  refine ⟨?_,nd.imp fun {p u} ne => List.disjoint_left.mpr fun z a b => ?_⟩
  · intro q mq
    apply List.Nodup.of_map B.atlas.set
    rw [fit.kids,fit.sound.child_order c (fit.member.mp mq)]
    exact (schedule_spec _).2.1
  · exact ne (Option.some.inj ((fit.child_of a).2.symm.trans (fit.child_of b).2))

theorem sum_le (c : Contacts h t j ps) :
    (B.order.map (visits B)).sum ≤ (B.atlas.ring.map (scanRows B)).sum := by
  have eq (xs : List (ID n r N)) : (xs.map (visits B)).sum =
      ((xs.flatMap B.children).map (scanRows B)).sum := by
    induction xs with
    | nil => rfl
    | cons q xs ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      rfl
  rw [eq,← List.sum_toFinset _ (fit.once c),← List.sum_toFinset _ fit.sound.nd]
  apply Finset.sum_le_sum_of_subset
  intro q mq
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mq)
  exact List.mem_toFinset.mpr (fit.child_of m).1

theorem count : B.order.length = B.atlas.ring.length := by
  rw [fit.order,fit.sound.perm.1.length_eq]

theorem capacity_sum :
    (B.atlas.ring.map (scanRows B)).sum =
      B.atlas.ring.length + ∑ H ∈ cuts s Z t j, (localSupport univ H).card := by
  have eq : B.atlas.ring.map (fun p => (B.info p).cap) =
      (B.atlas.ring.map B.atlas.set).map capacity := by
    rw [List.map_map]
    exact List.map_congr_left fun p m => (fit.info p m).2.2.2.2.1
  unfold scanRows
  rw [List.sum_map_add,eq,← List.sum_toFinset _ fit.sound.unique,
    fit.sound.enumeration s Z]
  simp
  rfl

end Fits
end UMP.UnitWall
