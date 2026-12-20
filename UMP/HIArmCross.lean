import UMP.HIFreezeProofEdges

/-!
# The first possible edge between two arms

The statement for the upper cursor also applies just before a blossom.
The lower bound on the sum of the levels is orientation independent.
Once both rank bounds hold, the two levels are fixed. For the lower
slot comparison we reuse the actual upper slot, so we need no assumption
that a label has just one occurrence in the scan lists.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {s : State V F} {c : Config V} {k h i j : ℕ} {x y u v : V}

theorem Core.first_contact (core : c.Core s) (bounds : Bounded s)
    (active : s.Available) (order : SlotOrder s) (least : c.model.Bound s k)
    (cursor : c.model.ContactCursor s k x y)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (ru : c.rank s u ≤ c.rank s x) (rv : c.rank s v ≤ c.rank s y)
    (sep : s.block u ≠ s.block v) (adj : Adj s.A u v) :
    u = x ∧ v = y := by
  obtain ⟨h,i,j,kh,hh,sx,sy,cur⟩ := cursor
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ sx
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ sy
  change c.height s x = h at ex
  change c.height s y = 2*k+1-h at ey
  obtain ⟨p,hp⟩ := (active u lu).resolve_right fun z => sep (z _ adj)
  obtain ⟨q,hq⟩ := (active v lv).resolve_right fun z => sep.symm (z _ adj.symm)
  obtain ⟨a,sa⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨b,sb⟩ := List.mem_iff_getElem?.mp hq
  have ep : c.height s u = p := (core.ord.slots _ _ _ sa).2
  have eq : c.height s v = q := (core.ord.slots _ _ _ sb).2
  have up := bounds.monotone lu lx ru
  have lo := bounds.monotone lv ly rv
  have sum : 2*k+1 ≤ p+q := by
    rcases le_total q p with ge|ge
    · exact least _ _ _ _ ⟨ge,u,v,sa,sb,edge_iff.mpr adj,bne_iff_ne.mpr sep⟩
    · rw [Nat.add_comm p q]
      exact least _ _ _ _ ⟨ge,v,u,sb,sa,edge_iff.mpr adj.symm,bne_iff_ne.mpr sep.symm⟩
  have eh : p = h := by omega
  have el : q = 2*k+1-h := by omega
  rw [eh] at sa ep
  rw [el] at sb eq
  have edge : c.model.Edge s h a (2*k+1-h) b :=
    ⟨by omega,u,v,sa,sb,edge_iff.mpr adj,bne_iff_ne.mpr sep⟩
  have row : i ≤ a := by
    rcases cur _ _ _ _ edge (by omega) with lt|⟨_,lt|⟨e,_⟩⟩ <;> omega
  have first : u = x := by
    apply core.ord.unique _ _ lu lx
    exact le_antisymm ru ((rank_le (bounds _ lx).le (bounds _ lu).le).mpr
      (.inr ⟨ex.trans ep.symm,order.le sx sa row⟩))
  subst u
  have again : c.model.Edge s h i (2*k+1-h) b :=
    ⟨by omega,x,v,sx,sb,edge_iff.mpr adj,bne_iff_ne.mpr sep⟩
  have col : j ≤ b := by
    rcases cur _ _ _ _ again (by omega) with lt|⟨_,lt|⟨_,le⟩⟩ <;> omega
  exact ⟨rfl,core.ord.unique _ _ lv ly (le_antisymm rv
    ((rank_le (bounds _ ly).le (bounds _ lv).le).mpr
      (.inr ⟨ey.trans eq.symm,order.le sy sb col⟩)))⟩

theorem StageData.first_contact {P : State V F → Prop}
    (data : c.StageData s) (core : c.Core s) (bounds : Bounded s)
    (scan : c.model.Inspecting P k h i j s) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (ru : c.rank s u ≤ c.rank s x) (rv : c.rank s v ≤ c.rank s y)
    (sep : s.block u ≠ s.block v) (adj : Adj s.A u v) :
    u = x ∧ v = y := by
  obtain ⟨order,_,_,_,facts,_⟩ := data
  exact core.first_contact bounds facts.active order scan.edge
    ⟨h,i,j,kh,hh,high,low,scan.cursor⟩ lu lv ru rv sep adj

theorem OuterHit.arm_blocks (a : c.OuterHit s k x y) (hu : u ∈ s.path x) (hv : v ∈ s.path y) :
    s.block u ≠ s.block v := by
  intro eq
  apply a.diff _ ((a.forest.walks.path _ a.lx).closed hu).1
  rw [eq]
  exact ((a.forest.walks.path _ a.ly).closed hv).1

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y u v : Vertex n r (N+1)}

theorem hit_stage_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (setup s (Blocks.active A s) N).StageData t := by
  let c := setup s (Blocks.active A s) N
  have a := (metered_input hs bound k).2.2.2.2.2
  rw [hit] at a
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at a
  obtain ⟨_,tr⟩ := a.1.1.2.2.2
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have support : ∀ u v, Adj (chartAt A s N) u v → u ∈ c.roots ∨ u ∈ c.input := by
    obtain ⟨d,_⟩ := Certified.table_spec hs
    rw [chartAt_eq d]
    exact support_padded d
  exact (start.stage support).trace (setup_bank bound) tr

theorem hit_arm_cross (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (hu : u ∈ t.path x) (hv : v ∈ t.path y)
    (lu : t.labeled u = true) (lv : t.labeled v = true)
    (adj : Adj t.A u v) :
    let c := setup s (Blocks.active A s) N
    (u = x ∧ v = y) ∨ c.rank t x < c.rank t u ∨ c.rank t y < c.rank t v := by
  intro c
  by_cases ru : c.rank t u ≤ c.rank t x
  · by_cases rv : c.rank t v ≤ c.rank t y
    · have a := outer_data hs bound hit
      exact .inl (a.core.first_contact a.forest.tracked.table.budget a.active
        (hit_stage_data hs bound hit).1 a.least (hit_cursor hs bound hit)
        lu lv ru rv (a.arm_blocks hu hv) adj)
    · exact .inr (.inr (lt_of_not_ge rv))
  · exact .inr (.inl (lt_of_not_ge ru))

end UMP.HI.Reverse
