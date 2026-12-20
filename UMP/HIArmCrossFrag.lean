import UMP.HIArmCrossLive
import UMP.HIArmPartsTrace
import UMP.HIFragBridge

/-!
# The cross edge of the actual stored fragments

This applies to arbitrary fragments ranked at most as high as the
corresponding arm end. The exception for a retired vertex in a fragment
needs no extra rank assumption: a cross-block edge would require a slot.
-/

namespace UMP.HI.Config
variable {V F : Type} {c : Config V} {s : State V F} {k : ℕ} {x y z w u v : V}

theorem ArmPart.endpoint (a : c.ArmPart s x) : x ∈ s.frag x := by
  obtain ⟨_,b,_,e,_⟩ := a
  simp [e]

theorem ArmPart.on_path (a : c.ArmPart s x) (m : u ∈ s.frag x) : u ∈ s.path x := by
  obtain ⟨_,_,e,_⟩ := a
  rw [e]
  exact List.mem_append_right _ m

variable [Field F]

theorem ArmPart.cross_rank (a : c.ArmPart s z) (active : s.Available) (live : s.LiveSlots)
    (hu : u ∈ s.frag z) (sep : s.block u ≠ s.block v) (adj : Adj s.A u v) :
    c.rank s u ≤ c.rank s z := by
  obtain ⟨l,h⟩ := a.member hu
  exact h.resolve_right fun ret => sep (live.sealed active l ret.1 _ adj)

variable [DecidableEq V] [Fintype V] [DecidableEq F]

theorem Core.first_fragment_contact (core : c.Core s) (bounds : Bounded s)
    (active : s.Available) (order : SlotOrder s) (least : c.model.Bound s k)
    (cursor : c.model.ContactCursor s k x y) (live : s.LiveSlots)
    (l : c.ArmPart s z) (r : c.ArmPart s w)
    (rz : c.rank s z ≤ c.rank s x) (rw : c.rank s w ≤ c.rank s y)
    (hu : u ∈ s.frag z) (hv : v ∈ s.frag w)
    (sep : s.block u ≠ s.block v) (adj : Adj s.A u v) :
    z = x ∧ w = y ∧ u = x ∧ v = y := by
  have ru := l.cross_rank active live hu sep adj
  have rv := r.cross_rank active live hv sep.symm adj.symm
  have lu := (l.member hu).1
  have lv := (r.member hv).1
  obtain ⟨rfl,rfl⟩ := core.first_contact bounds active order least cursor lu lv
    (ru.trans rz) (rv.trans rw) sep adj
  exact ⟨core.ord.unique _ _ (l.member l.endpoint).1 lu (le_antisymm rz ru),
    core.ord.unique _ _ (r.member r.endpoint).1 lv (le_antisymm rw rv),rfl,rfl⟩

theorem OuterHit.last_fragments (a : c.OuterHit s k x y)
    (parts : c.ArmParts s) (live : s.LiveSlots) (order : SlotOrder s)
    (cursor : c.model.ContactCursor s k x y) :
    c.ArmPart s x ∧ c.ArmPart s y ∧
    Disjoint (s.frag x).toFinset (s.frag y).toFinset ∧
    ∀ u ∈ s.frag x, ∀ v ∈ s.frag y, Adj s.A u v ↔ u = x ∧ v = y := by
  have slots := cursor
  obtain ⟨h,i,j,_,_,sx,sy,_⟩ := slots
  have l := parts _ a.lx (live _ ⟨h,VL.member sx⟩)
  have r := parts _ a.ly (live _ ⟨_,VL.member sy⟩)
  refine ⟨l,r,Finset.disjoint_left.mpr ?_,?_⟩
  · intro u hu hv
    exact a.diff _ (l.on_path (List.mem_toFinset.mp hu)) (r.on_path (List.mem_toFinset.mp hv))
  · intro u hu v hv
    refine ⟨fun adj => ?_,?_⟩
    · exact (a.core.first_fragment_contact a.forest.tracked.table.budget a.active order a.least
        cursor live l r le_rfl le_rfl hu hv (a.arm_blocks (l.on_path hu) (r.on_path hv)) adj).2.2
    · rintro ⟨rfl,rfl⟩
      exact a.edge

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_live_parts (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    t.LiveSlots ∧ (setup s (Blocks.active A s) N).ArmParts t := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  exact ⟨(State.LiveSlots.trace (setup_bank bound) ne tr).1,
    ArmParts.trace (setup_bank bound) ne tr⟩

theorem hit_last_fragments (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    c.ArmPart t x ∧ c.ArmPart t y ∧
    Disjoint (t.frag x).toFinset (t.frag y).toFinset ∧
    ∀ u ∈ t.frag x, ∀ v ∈ t.frag y, Adj t.A u v ↔ u = x ∧ v = y := by
  obtain ⟨live,parts⟩ := hit_live_parts hs bound hit
  exact (outer_data hs bound hit).last_fragments parts live
    (hit_stage_data hs bound hit).1 (hit_cursor hs bound hit)

theorem hit_last_rigid (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (odd : Odd (t.frag x).toFinset.card)
    (left : Rigid t ((t.frag x).toFinset.erase x))
    (right : Rigid t ((t.frag y).toFinset.erase y)) :
    Rigid t ((t.frag x).toFinset ∪ (t.frag y).toFinset) := by
  obtain ⟨l,r,d,only⟩ := hit_last_fragments hs bound hit
  exact Rigid.link (outer_data hs bound hit).core.bi d (List.mem_toFinset.mpr l.endpoint)
    (List.mem_toFinset.mpr r.endpoint) odd (fun u hu v hv =>
      (only u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)).mp) left right

end UMP.HI.Reverse
