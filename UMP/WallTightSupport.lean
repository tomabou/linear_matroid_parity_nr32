import UMP.WallJoinMatrix
import UMP.WallRecoverNames
import UMP.WallRecordStages

/-! # Physical support at a recorded wall

For any list drawn from the table, recover the grade and the child of
each nonzero coordinate. The only slots with a coordinate inside a
child are one of its exits or the inherited start. This applies before
requiring a prefix, a nonzero determinant or a particular probe.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Sum

set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {h : Completed A s Z} {ps : List (Frozen.Pivot (Node n r N))}
    {u v : V (Fin xs.length) Bool} {w : Node n r N ⊕ Node n r N}

omit [Field F] in
theorem forget_tag (s : UMP.Selection n) (Z : Finset (Fin r)) (z : Node n r N) :
    Sum.elim id id (tagged s Z z) = z := by
  simp only [tagged,Named.tag]
  split <;> rfl

theorem projected_column (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (early : later (Plan.step xs) u = false) :
    rawValue s Z t j H xs (project (owner xs) u) = recoveryColumn s Z t j H xs u := by
  rcases u with i|i|(_|_)
  · change (first s Z t j H (xs.get i).owner).value = (xs.get i).enter.value
    have zero : (xs.get i).index - 1 = 0 := by_contra fun no =>
      Bool.false_ne_true (early.symm.trans (decide_eq_true no))
    rcases (mem_table c mh).mp (onTable _ (xs.get_mem i)) with
      ⟨_,_,eq⟩|⟨C,_,m,a,mem,eq⟩
    · rw [← eq]; rfl
    rw [← eq] at zero ⊢
    change m - 1 = 0 at zero
    have pos := (mem_ladder.mp mem).1
    have one : m = 1 := by omega
    rw [one]
    rfl
  · rfl
  · rfl
  · rfl

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem physical_level (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (nz : recoveryColumn s Z t j H xs u w ≠ 0) (k : ℕ) :
    Sum.elim id id w ∈ H ∧ slotLevel s Z t j w = recoveryGrade s Z t j H k xs u := by
  have gr : (∃ z ∈ H, w = tagged s Z z) ∧
      slotLevel s Z t j w = recoveryGrade s Z t j H k xs u := by
    rcases u with i|i|(_|_)
    · exact (table_graded h good bound hit mh valid (onTable _ (xs.get_mem i))).1 w nz
    · exact (table_graded h good bound hit mh valid (onTable _ (xs.get_mem i))).2 w nz
    · exact anchor_graded (scheduleLog_contacts h good bound hit) mh w nz
    · exact (nz rfl).elim
  obtain ⟨⟨z,mz,eq⟩,l⟩ := gr
  exact ⟨by rw [eq,forget_tag]; exact mz,l⟩

theorem physical_in_child (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (nz : recoveryColumn s Z t j H xs u w ≠ 0)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C) (inside : Sum.elim id id w ∈ C) :
    collapseKey xs (project (owner xs) u) = inl (inr C,true) ∨
    project (owner xs) u = inr (inr false) ∧ lookupTip s Z t j H ∈ C := by
  have c := scheduleLog_contacts h good bound hit
  rcases u with i|i|(_|_)
  · change (xs.get i).enter.value w ≠ 0 at nz
    rcases (mem_table c mh).mp (onTable _ (xs.get_mem i)) with
      ⟨e,me,eq⟩|⟨J,mj,m,a,_,eq⟩
    · rw [← eq] at nz
      change axis s Z (F := F) (inl (e,false)) w ≠ 0 at nz
      rw [axis_support nz,forget_tag] at inside
      exact ((direct_inside c mh me false).2 C ch inside).elim
    rw [← eq] at nz
    change (entrance s Z t j H J m).value w ≠ 0 at nz
    by_cases first : m = 1
    · subst m
      by_cases inheritedTip : lookupTip s Z t j H ∈ J
      · exact (nz (by simp [entrance,inheritedTip])).elim
      obtain ⟨_,val,_,directAt,_⟩ := ordinary c mh mj inheritedTip
      rw [val] at nz
      rw [axis_support nz,forget_tag] at inside
      exact (directAt C ch inside).elim
    · exact (nz (by simp [entrance,first])).elim
  · change (xs.get i).exit.value w ≠ 0 at nz
    rcases (mem_table c mh).mp (onTable _ (xs.get_mem i)) with
      ⟨e,me,eq⟩|⟨J,mj,m,a,mem,eq⟩
    · rw [← eq] at nz
      change axis s Z (F := F) (inl (e,true)) w ≠ 0 at nz
      rw [axis_support nz,forget_tag] at inside
      exact ((direct_inside c mh me true).2 C ch inside).elim
    rw [← eq] at nz
    obtain ⟨⟨z,mz,ez⟩,_⟩ := column_support h good bound hit mj.1 (valid J mj) mem nz
    rw [ez,forget_tag] at inside
    have same := c.reduced_external_buds.child_unique mj ch mz inside
    left
    change inl ((xs.get i).owner,true) = _
    rw [← eq,← same]
    rfl
  · change axis s Z (F := F) (lookupTip s Z t j H) w ≠ 0 at nz
    rw [axis_support nz,forget_tag] at inside
    exact .inr ⟨rfl,inside⟩
  · exact (nz rfl).elim

theorem physical_apart (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (ne : project (owner xs) u ≠ project (owner xs) v)
    (clear : clash (lookupTip s Z t j H) (collapseKey xs (project (owner xs) u))
      (collapseKey xs (project (owner xs) v)) = false)
    {z} (nz : recoveryColumn s Z t j H xs u w ≠ 0)
    (nz' : recoveryColumn s Z t j H xs v z ≠ 0)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C) (inside : Sum.elim id id w ∈ C) :
    Sum.elim id id z ∉ C := by
  intro inside'
  rcases physical_in_child h good bound hit mh valid onTable nz ch inside with a|⟨a,ma⟩ <;>
    rcases physical_in_child h good bound hit mh valid onTable nz' ch inside' with b|⟨b,mb⟩
  · simp [a,b,clash] at clear
  · rw [a,b] at clear
    simp [collapseKey,clash,mb] at clear
  · rw [a,b] at clear
    simp [collapseKey,clash,ma] at clear
  · exact ne (a.trans b.symm)

end UMP.HI.PhaseLink.Reduced.Static.Join
