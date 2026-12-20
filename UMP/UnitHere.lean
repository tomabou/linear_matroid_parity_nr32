import UMP.UnitTickets

/-!
# Reading a postorder step

A single invariant relates the previously written rows, both schedules
and the actual coefficient entries. The interpretation of the numbered
tickets gives the original table in exactly the same order.
-/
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

structure Here (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) (B : Catalog n r N F) (D : Bank n r N F)
    (p : ID n r N) (prev : Cache n r N F) : Prop where
  fits : Fits B s Z t j ps
  rows : Aligned B.atlas D prev
  inRing : p ∈ B.atlas.ring
  contacts : Contacts h t j ps
  ready : ChildrenOK s Z t j ps (B.atlas.set p) prev

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem cut : B.atlas.set p ∈ cuts s Z t j := w.fits.sound.here s Z w.inRing

theorem known (m : q ∈ B.children p) : q ∈ B.atlas.ring :=
  (w.fits.sound.member_child.mp (w.fits.kids ▸ m)).1

theorem stamp : t.tick (B.atlas.set p) = p.1 := w.fits.sound.stamp w.inRing

theorem tip : (B.info p).tip = lookupTip s Z t j (B.atlas.set p) :=
  (w.fits.info p w.inRing).1

theorem direct : (B.info p).direct = (Records.directIds s Z t j (B.atlas.set p)).sort (· ≤ ·) :=
  (w.fits.info p w.inRing).2.2.2.1

theorem start : (B.info p).start = Records.beginAt s Z t j (B.atlas.set p) :=
  (w.fits.info p w.inRing).2.2.2.2.2.1

theorem room : (B.info p).room = limit s Z t j (B.atlas.set p) :=
  (w.fits.info p w.inRing).2.2.2.2.2.2.1

theorem order : (B.children p).map B.atlas.set = scheduleWalls (wallKids s Z t j (B.atlas.set p)) :=
  w.fits.kids ▸ w.fits.sound.child_order w.contacts w.inRing

theorem child (m : q ∈ B.children p) :
    Child ((setup s Z N).frozen t j).positivePart (B.atlas.set p) (B.atlas.set q) := by
  apply (w.contacts.src.wallKids_child w.cut).mp
  rw [← Records.scheduled,← w.order]
  exact List.mem_map_of_mem m

theorem table :
    (tickets B D p).map (explain s Z t j (B.atlas.set p) prev B.atlas D) =
      Records.table s Z t j (B.atlas.set p) prev := by
  rw [tickets,Records.table,Records.allChildren,← w.direct,← w.order,List.map_append,
    List.map_flatMap,List.flatMap_map]
  congr 1
  · rw [List.map_map]; rfl
  apply List.flatMap_congr
  intro q m
  rw [← stairs_eq w.fits w.rows (w.known m),List.map_map,List.map_map]
  rfl

theorem allowed {x : Ticket n r N} (m : x ∈ tickets B D p) : legal B.atlas D x := by
  rw [tickets,List.mem_append] at m
  rcases m with u|v
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    trivial
  obtain ⟨q,mq,mk⟩ := List.mem_flatMap.mp v
  obtain ⟨z,ms,rfl⟩ := List.mem_map.mp mk
  obtain ⟨k,_,mk'⟩ := List.mem_flatMap.mp ms
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mk'
  exact ⟨w.known mq,mi⟩

end Here
end UMP.UnitWall
