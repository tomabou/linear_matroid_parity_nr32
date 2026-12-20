import UMP.UnitFreeze
import UMP.UnitRadix
import UMP.UnitHIWallKey

/-!
# Naming positive cuts by a pair of scalar addresses

A cut is emitted just on its first page. Its physical name is the pair
(page number, block representative). Reading a name or testing membership
takes a bounded number of scalar accesses. Sets occur only in the
specification of the resulting directory.
-/
namespace UMP.UnitSearch

abbrev Slot (V : Type) := ℕ × V

structure Atlas (V : Type) where
  rows : Array (Page V)

namespace Atlas

variable {V F : Type} {a : Atlas V} {p q : Slot V} {i : ℕ}

def ofBook (d : List (Page V)) : Atlas V := ⟨d.reverse.toArray⟩

def row (a : Atlas V) (i : ℕ) : Page V :=
  a.rows[i]?.getD ⟨[],fun _ => [],fun _ => none,fun _ => 0⟩

def members (a : Atlas V) (p : Slot V) := (a.row p.1).groups p.2

def owns [DecidableEq V] (a : Atlas V) (p : Slot V) (x : V) :=
  (a.row p.1).owner x == some p.2

def fresh (a : Atlas V) (i : ℕ) (b : V) := (a.row i).time b == i

def bornAt (a : Atlas V) (i : ℕ) : List (Slot V) :=
  ((a.row i).names.filter (a.fresh i)).map (i,·)

def ring (a : Atlas V) := (List.range a.rows.size).flatMap a.bornAt

theorem emitted : p ∈ a.ring ↔ p.1 < a.rows.size ∧ p.2 ∈ (a.row p.1).names ∧
    (a.row p.1).time p.2 = p.1 := by
  rcases p with ⟨k,b⟩
  simp [ring,bornAt,fresh]

def set [DecidableEq V] (a : Atlas V) (p : Slot V) := (a.row p.1).set p.2

structure Valid [DecidableEq V] (a : Atlas V) (L : List V) (t : HI.State V F) (j : ℕ) : Prop where
  size : a.rows.size = j
  row : ∀ i < a.rows.size, Page.Valid L (a.row i) t i

variable [DecidableEq V] {L : List V} {t : HI.State V F} {j : ℕ}

theorem valid {book : List (Page V)} (d : Diary L book t j) :
    Valid (ofBook book) L t j := by
  have eq : (ofBook book).rows.size = j := by simp [ofBook,d.size]
  refine ⟨eq,fun i lt => ?_⟩
  obtain ⟨u,w,v⟩ := d.rows i (eq ▸ lt)
  simpa [ofBook,row,w] using (show Page.Valid L
    ((book.reverse[i]?).getD ⟨[],fun _ => [],fun _ => none,fun _ => 0⟩) t i by rw [w]; exact v)

namespace Valid
variable (v : Valid a L t j)

include v

theorem nd : a.ring.Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro i m
    exact ((v.row _ (List.mem_range.mp m)).nd.filter _).map (by
      intro x y e; exact (Prod.mk.inj e).2)
  · refine List.nodup_range.imp ?_
    intro i k ne p u w
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨d,_,e⟩ := List.mem_map.mp w
    exact ne (Prod.mk.inj e).1.symm

theorem stamp (m : p ∈ a.ring) : t.tick (a.set p) = p.1 := by
  obtain ⟨lt,h,e⟩ := emitted.mp m
  exact ((v.row _ lt).source _ h).2.symm.trans e

theorem inhabited (m : p ∈ a.ring) : (a.set p).Nonempty := by
  obtain ⟨lt,h,_⟩ := emitted.mp m
  exact (v.row _ lt).nonempty _ h

theorem owner (m : p ∈ a.ring) (x : V) :
    (a.row p.1).owner x = some p.2 ↔ x ∈ a.set p := by
  obtain ⟨lt,h,_⟩ := emitted.mp m
  rw [(v.row _ lt).owner, and_iff_right h]; rfl

theorem test (m : p ∈ a.ring) (x : V) : a.owns p x = true ↔ x ∈ a.set p := by
  rw [owns,beq_iff_eq,v.owner m]

theorem sorted (m : p ∈ a.ring) :
    a.members p = L.filter (fun x => decide (x ∈ a.set p)) := by
  obtain ⟨lt,h,_⟩ := emitted.mp m
  exact (v.row _ lt).order _ h

theorem inj (m : p ∈ a.ring) (n : q ∈ a.ring) (e : a.set p = a.set q) : p = q := by
  have i := (v.stamp m).symm.trans ((congrArg t.tick e).trans (v.stamp n))
  obtain ⟨x,h⟩ := v.inhabited m
  have u := (v.owner m x).mpr h
  rw [i] at u
  exact Prod.ext i (Option.some.inj (u.symm.trans ((v.owner n x).mpr (e ▸ h))))

theorem unique : (a.ring.map a.set).Nodup :=
  v.nd.map_on (fun _ u _ w => v.inj u w)

end Valid
end Atlas
end UMP.UnitSearch

namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

abbrev Sound (a : Atlas (Node n r N)) (t : State (Node n r N) F) (j : ℕ) :=
  a.Valid (vertices n r N) t j

namespace Valid
variable (v : Sound a t j)
include v

theorem here (s : UMP.Selection n) (Z : Finset (Fin r)) (m : p ∈ a.ring) :
    a.set p ∈ cuts s Z t j := by
  obtain ⟨lt,h,_⟩ := emitted.mp m
  exact in_cuts_at (lt.trans_eq v.size) ((v.row _ lt).source _ h).1

theorem covers (m : H ∈ cuts s Z t j) : ∃ p ∈ a.ring, a.set p = H := by
  obtain ⟨lt,act⟩ := (active_first (setup s Z N) t H j).mpr (in_cuts.mp m)
  have u := lt.trans_eq v.size.symm
  obtain ⟨b,mem,e⟩ := (v.row _ u).covers _ act
  exact ⟨(_,b),emitted.mpr ⟨u,mem,((v.row _ u).source _ mem).2.trans (congrArg t.tick e)⟩,e⟩

theorem enumeration (s : UMP.Selection n) (Z : Finset (Fin r)) :
    (a.ring.map a.set).toFinset = cuts s Z t j := by
  ext H
  rw [List.mem_toFinset,List.mem_map]
  exact ⟨by rintro ⟨p,m,rfl⟩; exact v.here s Z m,v.covers⟩

theorem listed (m : p ∈ a.ring) :
    a.members p = Peel.ordered wallID wallID_inj (a.set p) :=
  (v.sorted m).trans (list_eq _)

theorem count (m : p ∈ a.ring) : (a.members p).length = (a.set p).card := by
  have nd : (a.members p).Nodup := (v.sorted m).symm ▸ (all _ _ _).1.filter _
  exact (List.toFinset_card_of_nodup nd).symm

end Valid
end UMP.UnitSearch.Atlas
