import UMP.WallWidthVolume
import UMP.WallRecordPlan

/-!
# Streaming the private links of the explicit table

An exit retains its own record identifier. The target is the shared
entrance port of the next step, regardless of how many choices use it.
An inherited first entrance instead uses the parent's single anchor.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse
open Reverse.ExternalBuds

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C J : Wall n r N} {row : ℕ → Entry n r N F}
    {prev : Cache n r N F} {p q : Pair n r N F} {z : Port n r N F}
    {i k : ℕ}

section
variable (s Z t j H C row prev)

def childLinks : List (Option (Pair n r N F) × Port n r N F) :=
  let L := last C row
  let first := if 0 < L ∧ lookupTip s Z t j H ∈ C then
    [(none,entrance s Z t j H C 1)] else []
  first ++ ((ladder C row).filter fun a => a.1 < L).map fun a =>
    (some (materialize s Z t j H C row a),entrance s Z t j H C (a.1+1))

def links :=
  (scheduleWalls (wallKids s Z t j H)).flatMap fun K =>
    childLinks s Z t j H K (prev K)

theorem childLinks_length : (childLinks s Z t j H C row).length ≤ (ladder C row).length := by
  simp only [childLinks,List.length_append,List.length_map]
  split
  · next yes =>
      rw [List.length_singleton,add_comm]
      apply Nat.succ_le_of_lt
      exact List.length_filter_lt_length_iff_exists.mpr
        ⟨(last C row,_),mem_ladder.mpr ⟨yes.1,le_rfl,Plan.first_mem _ _⟩,by simp⟩
  · simp only [List.length_nil,zero_add]
    exact List.length_filter_le _ _

theorem links_length :
    (links s Z t j H prev).length ≤ (table s Z t j H prev).length := by
  rw [table,List.length_append,links,allChildren,List.length_flatMap,List.length_flatMap]
  refine le_trans (List.sum_le_sum ?_) (Nat.le_add_left _ _)
  intro K _
  rw [List.length_map]
  exact childLinks_length _ _ _ _ _ _ _

end

private theorem childLinks_none :
    (none,z) ∈ childLinks s Z t j H C row ↔
      0 < last C row ∧ lookupTip s Z t j H ∈ C ∧ entrance s Z t j H C 1 = z := by
  simp only [childLinks,List.mem_append,List.mem_map]
  split <;> simp_all [eq_comm]

private theorem childLinks_some :
    (some p,z) ∈ childLinks s Z t j H C row ↔
      ∃ i a, (i,a) ∈ ladder C row ∧ i < last C row ∧
        materialize s Z t j H C row (i,a) = p ∧ entrance s Z t j H C (i+1) = z := by
  simp only [childLinks,List.mem_append,List.mem_map]
  split <;> simp [Prod.exists,and_assoc]

private theorem entrance_joint (lo : 0 < i) :
    (entrance s Z t j H C i).wire = Wire.joint J k ↔
      C = J ∧ i = k+1 ∧ 0 < k := by
  by_cases one : i = 1
  · subst i
    by_cases m : lookupTip s Z t j H ∈ C <;> simp [entrance,m]
  · simp [entrance,one]
    intro _
    omega

private theorem entrance_anchor :
    (entrance s Z t j H C i).wire = Wire.anchor ↔ i = 1 ∧ lookupTip s Z t j H ∈ C := by
  by_cases one : i = 1 <;> by_cases m : lookupTip s Z t j H ∈ C <;> simp [entrance,one,m]

/-- The target entrance occurs on the table even if the next step is a
gap with a single zero option. -/
private theorem present (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (lo : 0 < i) (hi : i ≤ last C (prev C)) :
    ∃ q ∈ table s Z t j H prev, q.enter = entrance s Z t j H C i :=
  ⟨_,(mem_table c mh).mpr (.inr
    ⟨C,ch,i,_,mem_ladder.mpr ⟨lo,hi,Plan.first_mem _ _⟩,rfl⟩),rfl⟩

theorem links_anchor (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    (none,z) ∈ links s Z t j H prev ↔
      (∃ q ∈ table s Z t j H prev, q.enter = z) ∧ z.wire = Wire.anchor := by
  simp only [links,List.mem_flatMap,scheduled,c.src.wallKids_child mh,childLinks_none]
  constructor
  · rintro ⟨C,ch,lo,inC,rfl⟩
    exact ⟨present c mh ch (by decide) lo,entrance_anchor.mpr ⟨rfl,inC⟩⟩
  · rintro ⟨⟨q,m,rfl⟩,anchor⟩
    rcases (mem_table c mh).mp m with ⟨e,_,rfl⟩|⟨C,ch,i,a,mem,rfl⟩
    · contradiction
    obtain ⟨rfl,inC⟩ := entrance_anchor.mp anchor
    exact ⟨C,ch,(mem_ladder.mp mem).2.1,inC,rfl⟩

/-- The stream indexes every private unit coefficient, with no factor
for multiplicity at the receiving entrance. -/
theorem links_joint (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    (some p,z) ∈ links s Z t j H prev ↔
      p ∈ table s Z t j H prev ∧ (∃ q ∈ table s Z t j H prev, q.enter = z) ∧
      ∃ C k, p.exit.wire = Wire.joint C k ∧ z.wire = Wire.joint C k := by
  simp only [links,List.mem_flatMap,scheduled,c.src.wallKids_child mh,childLinks_some]
  constructor
  · rintro ⟨C,ch,i,a,mem,hi,rfl,rfl⟩
    have lo := (mem_ladder.mp mem).1
    exact ⟨(mem_table c mh).mpr (.inr ⟨C,ch,i,a,mem,rfl⟩),
      present c mh ch (by omega) hi,C,i,rfl,
      (entrance_joint (by omega)).mpr ⟨rfl,rfl,lo⟩⟩
  · rintro ⟨mp,⟨q,mq,rfl⟩,K,k,l,r⟩
    rcases (mem_table c mh).mp mp with ⟨e,_,rfl⟩|⟨C,ch,i,a,mem,rfl⟩
    · contradiction
    change Wire.joint C i = Wire.joint K k at l
    obtain ⟨rfl,rfl⟩ := Wire.joint.inj l
    rcases (mem_table c mh).mp mq with ⟨e,_,rfl⟩|⟨J,_,d,b,m,rfl⟩
    · contradiction
    have bounds := mem_ladder.mp m
    obtain ⟨rfl,rfl,_⟩ := (entrance_joint bounds.1).mp r
    exact ⟨_,ch,i,a,mem,bounds.2.1,rfl,rfl⟩

theorem childLinks_nodup (ok : CorrectAt s Z t j ps C row) (H : Wall n r N) :
    (childLinks s Z t j H C row).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · split <;> simp
  · apply List.Nodup.map _ ((ladder_nodup ok).filter _)
    intro a b eq
    have same := Option.some.inj (Prod.mk.inj eq).1
    exact Prod.ext (congrArg Pair.index same) (congrArg Pair.support same)
  · intro a ma b mb eq
    subst b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
    split at ma <;> simp at ma

/-- Even if two distinct records have the same column, the link source
includes the child, the stage and the selected support or placeholder. -/
theorem links_nodup (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) :
    (links s Z t j H prev).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro C m
    exact childLinks_nodup (valid C ((c.src.wallKids_child mh).mp (scheduled.mp m))) H
  · apply (schedule_spec _).2.1.pairwise_of_forall_ne
    intro C m J n ne a left right
    rcases a with ⟨_|p,z⟩
    · have inside := (childLinks_none.mp left).2.1
      have other := (childLinks_none.mp right).2.1
      exact disjoint_left.mp (c.src.kid_disjoint ⟨C,scheduled.mp m⟩ ⟨J,scheduled.mp n⟩
        (fun e => ne (congrArg Subtype.val e))) inside other
    · obtain ⟨_,_,_,_,e,_⟩ := childLinks_some.mp left
      obtain ⟨_,_,_,_,f,_⟩ := childLinks_some.mp right
      exact ne (Sum.inr.inj (congrArg Pair.owner (e.trans f.symm)))

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Count the private coefficients on the same caches used by the
individual calls. This can also be applied to a common final cache. -/
theorem links_total (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (caches : Wall n r N → Cache n r N F)
    (valid : ∀ H ∈ cuts s Z t j, ChildrenOK s Z t j ps H (caches H)) :
    (∑ H ∈ cuts s Z t j, (links s Z t j H (caches H)).length) ≤ 5 * (n*j) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 5 (logged_total_volume h good bound hit))
  rw [mul_sum]
  exact sum_le_sum fun H m => (links_length _ _ _ _ _ _).trans
    ((valid H m).table_length_le c good bound hit m)

end UMP.HI.PhaseLink.Reduced.Static.Records
