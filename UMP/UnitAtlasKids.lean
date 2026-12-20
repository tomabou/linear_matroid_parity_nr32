import UMP.UnitAncestors

/-! # Distribution of the global decreasing order and local real pairs -/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

def children (a : Atlas (Node n r N)) := collectBins a.parent a.schedule

def maximal (a : Atlas (Node n r N)) := a.schedule.filter fun p => (a.parent p).isNone

def realId : Node n r N → Option (Fin n)
  | .inl (e,false) => some e
  | _ => none

def pairs (a : Atlas (Node n r N)) (p : Slot (Node n r N)) :=
  (a.members p).filterMap realId

def ownPair (a : Atlas (Node n r N)) (p : Slot (Node n r N)) (i : Fin n) :=
  (a.chain (.inl (i,false))).all fun q => decide (p.1 ≤ q.1)

def direct (a : Atlas (Node n r N)) (p : Slot (Node n r N)) :=
  (a.pairs p).filter (a.ownPair p)

theorem real_iff (x : Node n r N) (i : Fin n) :
    realId x = some i ↔ x = .inl (i,false) := by
  rcases x with ⟨y,_|_⟩|z <;> simp [realId]

theorem in_pairs (i : Fin n) : i ∈ a.pairs p ↔ Sum.inl (i,false) ∈ a.set p := by
  simp [pairs,set,Page.set,members,real_iff]

namespace Valid
variable (v : Sound a t j)
include v

theorem indices (m : p ∈ a.ring) : (a.pairs p).Pairwise (· < ·) := by
  rw [pairs,v.sorted m]
  refine ((ordered _ _ _).filter _).filterMap _ ?_
  intro x y lt i e k w
  rw [(real_iff _ _).mp e,(real_iff _ _).mp w] at lt
  simp only [wallID] at lt
  change i.val < k.val
  omega

theorem member_child : q ∈ a.children p ↔ q ∈ a.ring ∧ a.parent q = some p := by
  simp [children,collectBins_eq,v.scheduled]

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem child_order (c : Contacts h t j ps) (m : p ∈ a.ring) :
    (a.children p).map a.set = scheduleWalls (wallKids s Z t j (a.set p)) := by
  have sub : (a.children p).Sublist a.schedule := by
    rw [children,collectBins_eq]; exact List.filter_sublist
  have e : ((a.children p).map a.set).toFinset = wallKids s Z t j (a.set p) := by
    ext H
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨q,d,rfl⟩
      obtain ⟨u,w⟩ := v.member_child.mp d
      exact (v.below c u m).mp w
    · intro d
      obtain ⟨q,u,rfl⟩ := v.covers ((c.src.wallKids_child (v.here s Z m)).mp d).1
      exact ⟨q,v.member_child.mpr ⟨u,(v.below c u m).mpr d⟩,rfl⟩
  exact (v.ranked_sub c sub).trans (congrArg scheduleWalls e)

theorem maximal_order (c : Contacts h t j ps) :
    a.maximal.map a.set = scheduleWalls (maxima s Z t j) := by
  have e : (a.maximal.map a.set).toFinset = maxima s Z t j := by
    ext H
    simp only [maximal,List.mem_toFinset,List.mem_map,List.mem_filter,v.scheduled,
      Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨p,⟨m,d⟩,rfl⟩
      exact (v.highest c m).mp d
    · intro d
      obtain ⟨p,m,rfl⟩ := v.covers (s := s) (Z := Z) (H := H)
        (by rw [maxima_at_cuts] at d; exact (mem_filter.mp d).1)
      exact ⟨p,⟨m,(v.highest c m).mpr d⟩,rfl⟩
  exact (v.ranked_sub c (show a.maximal.Sublist a.schedule from List.filter_sublist)).trans
    (congrArg scheduleWalls e)

omit v in
theorem support (c : Contacts h t j ps) (m : H ∈ cuts s Z t j) (e : Fin n) :
    e ∈ localSupport univ H ↔ Sum.inl (e,false) ∈ H := by
  simp only [localSupport,mem_filter,mem_univ,true_and]
  exact ⟨by rintro ⟨b,u⟩; exact (c.src.real_complete m e b).mp u,fun u => ⟨false,u⟩⟩

theorem capacity_eq (c : Contacts h t j ps) (m : p ∈ a.ring) :
    (a.pairs p).length = capacity (a.set p) := by
  have nd := (v.indices m).imp (fun h => ne_of_lt h)
  have e : (a.pairs p).toFinset = localSupport univ (a.set p) := by
    ext i; rw [List.mem_toFinset,in_pairs,support c (v.here s Z m)]
  rw [capacity,← e,List.toFinset_card_of_nodup nd]

theorem emitted_direct (c : Contacts h t j ps) (m : p ∈ a.ring) (i : Fin n) :
    i ∈ a.direct p ↔ i ∈ Records.directIds s Z t j (a.set p) := by
  have mp := v.here s Z m
  simp only [direct,List.mem_filter,in_pairs,ownPair,List.all_eq_true,decide_eq_true_eq,
    Records.directIds,directPart_iff,support c mp]
  refine and_congr_right fun mem => ?_
  constructor
  · intro least k inside
    have ch := (c.src.wallKids_child mp).mp k.property
    obtain ⟨q,u,eq⟩ := v.covers (s := s) (Z := Z) (H := k.val) ch.1
    have l := least q (v.contained.mpr ⟨u,eq.symm ▸ (support c ch.1 i).mp inside⟩)
    rw [← v.stamp m,← v.stamp u,eq] at l
    exact (not_le.mpr (cut_tick_strict ch.1 mp ch.2.1)) l
  · intro dis q u
    obtain ⟨d,z⟩ := v.contained.mp u
    have mq := v.here s Z d
    rw [← v.stamp m,← v.stamp d,← monotone c mp mq mem z]
    by_contra no
    have below : a.set q ⊂ a.set p := ⟨(c.src.lam _ mp _ mq _ mem z).resolve_left no,no⟩
    obtain ⟨K,kid,sub⟩ := c.reduced_external_buds.child_over mp mq below
    exact dis ⟨K,(c.src.wallKids_child mp).mpr kid⟩ ((support c kid.1 i).mpr (sub z))

theorem direct_eq (c : Contacts h t j ps) (m : p ∈ a.ring) :
    a.direct p = (Records.directIds s Z t j (a.set p)).sort (· ≤ ·) := by
  have pw : (a.direct p).Pairwise (· < ·) := (v.indices m).filter _
  have e : (a.direct p).toFinset = Records.directIds s Z t j (a.set p) := by
    ext i; rw [List.mem_toFinset,v.emitted_direct c m]
  rw [← e]
  exact ((List.toFinset_sort (· ≤ ·) (pw.imp (fun h => ne_of_lt h))).mpr
    (pw.imp fun h => le_of_lt h)).symm

end Valid
end UMP.UnitSearch.Atlas
