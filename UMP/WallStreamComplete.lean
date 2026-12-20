import UMP.WallStreamPhysical
import UMP.WallRecordStages

/-! # No missing external contact between physical records

The condition concerns the two numerical values. Private wires and the
inherited connection to the first tip are treated separately. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.Border
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N ⊕ Node n r N} {u : Owner n r N} {b : Bool}
    {p q : Records.Pair n r N F} {z w : Records.Port n r N F}

theorem axis_side {a : Node n r N} (nz : Records.axis (F := F) s Z a x ≠ 0) :
    Cuts.side x = (setup s Z N).base a := by
  rw [Records.axis_support nz,tagged,Named.tag]
  cases (setup s Z N).base a <;> rfl

theorem address_of_port (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (m : p ∈ Records.table s Z t j H prev) (port : z = p.enter ∨ z = p.exit)
    (nz : z.value x ≠ 0) (side : Cuts.side x = b) :
    p.owner ∈ owners s Z t j H ∧
      ∃ a ∈ positions s Z t j prev p.owner b, read s Z t j H prev a = z := by
  rcases (Records.mem_table c mh).mp m with ⟨i,mi,rfl⟩|⟨K,ch,k,a,l,rfl⟩
  · have own : Sum.inl i ∈ owners s Z t j H := direct.mpr (directPart_iff.mp mi)
    refine ⟨own,?_⟩
    have present (d : Bool) (eq : z = Records.atom s Z t j i d) :
        ∃ a ∈ positions s Z t j prev (.inl i) b, read s Z t j H prev a = z := by
      subst z
      have same : decide (i ∈ s) = b :=
        (axis_side (s := s) (Z := Z) (a := Sum.inl (i,d)) nz).symm.trans side
      refine ⟨.inl (i,d),?_,rfl⟩
      cases d <;> simp [positions,same]
    exact port.elim (present false) (present true)
  · have own : Sum.inr K ∈ owners s Z t j H :=
      child.mpr ((c.src.wallKids_child mh).mpr ch)
    have sp := Records.split_read c ch.1
    obtain ⟨lo,hi,op⟩ := Records.mem_ladder.mp l
    refine ⟨own,?_⟩
    change ∃ a ∈ positions s Z t j prev (.inr K) b, read s Z t j H prev a = z
    rcases port with rfl|rfl
    · change (Records.entrance s Z t j H K k).value x ≠ 0 at nz
      by_cases eq : k = 1
      · subst k
        by_cases inside : lookupTip s Z t j H ∈ K
        · rw [(Records.inherited c mh ch inside).2.1] at nz
          exact (nz rfl).elim
        rw [(Records.ordinary c mh ch inside).2.1] at nz
        refine ⟨.inr (K,none),List.mem_map.mpr ⟨none,?_,rfl⟩,rfl⟩
        exact mem_contactList_none.mpr ⟨hi,(axis_side nz).symm.trans side⟩
      · exact (nz (by simp [Records.entrance,eq])).elim
    · cases a with
      | none => exact (nz rfl).elim
      | some R =>
        cases k with
        | zero => omega
        | succ i =>
          refine ⟨.inr (K,some (i+1,R)),List.mem_map.mpr ⟨some (i+1,R),?_,rfl⟩,rfl⟩
          have listed := Records.mem_options.mp op
          have cap := hi.trans (Records.last_le K (prev K))
          exact mem_contactList_some.mpr ⟨hi,
            ((valid _ ch).entrySide c ch.1 sp.1 sp.2.1 sp.2.2 cap listed nz b).mp side,
            listed⟩

/-- Every possible nonzero cross-unit coefficient is addressed by the sweep.
It suffices to witness one physical coordinate on each required side. -/
theorem table_complete (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (mp : p ∈ Records.table s Z t j H prev) (mq : q ∈ Records.table s Z t j H prev)
    (ne : p.owner ≠ q.owner) (left : z = p.enter ∨ z = p.exit)
    (right : w = q.enter ∨ w = q.exit)
    (nx : z.value x ≠ 0) (sx : Cuts.side x = true)
    (ny : w.value y ≠ 0) (sy : Cuts.side y = false) :
    ∃ a d, (a,d) ∈ cells s Z t j H prev ∧ group a = p.owner ∧ group d = q.owner ∧
      read s Z t j H prev a = z ∧ read s Z t j H prev d = w := by
  obtain ⟨u,a,ma,ea⟩ := address_of_port c mh valid mp left nx sx
  obtain ⟨v,d,md,ed⟩ := address_of_port c mh valid mq right ny sy
  refine ⟨a,d,?_,owned ma,owned md,ea,ed⟩
  rw [mem_cells,owned ma,owned md]
  exact ⟨u,v,ne,ma,md⟩

end UMP.HI.PhaseLink.Reduced.Static.Stream
