import UMP.WallRecordTable

/-! All ports on the finite table for a logged hit have the advertised
physical grade. This includes direct pairs, private entrances and gaps. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

open Shell.Chain

variable {a : Option (UMP.Selection n)} {prev : Cache n r N F} {p : Pair n r N F} {e : Fin n}

theorem direct_inside (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : e ∈ directIds s Z t j H) (b : Bool) :
    Sum.inl (e,b) ∈ H ∧
    ∀ C, Child ((setup s Z N).frozen t j).positivePart H C → Sum.inl (e,b) ∉ C := by
  obtain ⟨mem,out⟩ := directPart_iff.mp m
  obtain ⟨_,d,md⟩ := mem_filter.mp mem
  refine ⟨(c.src.real_complete mh e b).mpr ((c.src.real_complete mh e d).mp md),?_⟩
  intro C ch inside
  exact out ⟨C,(c.src.wallKids_child mh).mpr ch⟩ (mem_filter.mpr ⟨mem_univ _,b,inside⟩)

theorem direct_levels (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : e ∈ directIds s Z t j H) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.level (.inl (e,false)) + D.level (.inl (e,true)) = D.nodeTime H + 1 := by
  intro D
  obtain ⟨left,out⟩ := direct_inside c mh m false
  obtain ⟨right,_⟩ := direct_inside c mh m true
  have least : D.LCA (.inl (e,false)) (.inl (e,true)) H := by
    refine ⟨mh,left,right,?_⟩
    intro J mj x _
    by_contra no
    have sub := (c.reduced_external_buds.tree _ mh _ mj _ left x).resolve_left no
    obtain ⟨K,k,inside⟩ := c.reduced_external_buds.child_over mh mj ⟨sub,no⟩
    exact out K k (inside x)
  have mem : e ∈ touched s sᶜ := by simp [touched]
  have eq := (c.src.pool_adm sᶜ).real_levels _ (mem_image_of_mem realPair mem)
  change D.level (.inl (e,false)) + D.level (.inl (e,true)) -
    D.deadline (.inl (e,false)) (.inl (e,true)) = 1 at eq
  rw [least.time] at eq
  omega

/-- No restriction to the coordinates of previously chosen supports. -/
def Graded (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (port : Port n r N F) : Prop :=
  ∀ w, port.value w ≠ 0 →
    (∃ z ∈ H, w = tagged s Z z) ∧ slotLevel s Z t j w = port.grade

def Bounded (start deadline : ℕ) (p : Pair n r N F) : Prop :=
  start < p.enter.grade ∧ p.enter.grade ≤ deadline - start ∧
  start < p.exit.grade ∧ p.exit.grade ≤ deadline - start ∧
  p.enter.grade + p.exit.grade = deadline + 1

theorem axis_support {z : Node n r N} {w} (nz : axis (F := F) s Z z w ≠ 0) :
    w = tagged s Z z := by
  by_contra ne
  exact nz (Pi.single_eq_of_ne ne _)

theorem anchor_graded (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    Graded s Z t j H (anchor s Z t j H) := by
  intro w nz
  obtain rfl := axis_support nz
  exact ⟨⟨_,(split_read c mh).2.1,rfl⟩,level_tag _ _ _ _ _ _⟩

theorem atom_graded (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : e ∈ directIds s Z t j H) (b : Bool) :
    Graded s Z t j H (atom s Z t j e b) := by
  intro w nz
  obtain rfl := axis_support nz
  exact ⟨⟨_,(direct_inside c mh m b).1,rfl⟩,level_tag _ _ _ _ _ _⟩

theorem axis_narrow (s : UMP.Selection n) (Z : Finset (Fin r)) (z : Node n r N) :
    Band.Axis (axis (F := F) s Z z) := ⟨_,fun _ nz => axis_support nz⟩

theorem entrance_axis : Band.Axis (entrance s Z t j H C k).value := by
  unfold entrance
  dsimp only
  split
  · split
    · exact ⟨.inl (lookupTip s Z t j H),fun _ nz => (nz rfl).elim⟩
    · exact axis_narrow _ _ _
  · exact ⟨.inl (lookupTip s Z t j H),fun _ nz => (nz rfl).elim⟩

theorem table_sparse (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (m : p ∈ table s Z t j H prev) :
    Band.Axis p.enter.value ∧ Band.Two p.exit.value := by
  rcases (mem_table c mh).mp m with ⟨_,_,rfl⟩|⟨C,ch,i,b,mem,rfl⟩
  · exact ⟨axis_narrow _ _ _,(axis_narrow _ _ _).two⟩
  refine ⟨entrance_axis,?_⟩
  cases b with
  | none => exact ⟨.inl (lookupTip s Z t j H),.inl (lookupTip s Z t j H),fun _ nz => (nz rfl).elim⟩
  | some P =>
    obtain ⟨lo,hi,op⟩ := mem_ladder.mp mem
    exact (valid C ch i lo (hi.trans (last_le _ _))).narrow _ (mem_options.mp op)

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem entrance_graded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C) :
    Graded s Z t j H (entrance s Z t j H C k) := by
  intro w nz
  by_cases eq : k = 1
  · subst k
    have c := scheduleLog_contacts h good bound hit
    by_cases inside : lookupTip s Z t j H ∈ C
    · exact (nz (by rw [(inherited c mh ch inside).2.1];rfl)).elim
    obtain ⟨_,val,mb,_,time⟩ := ordinary c mh ch inside
    rw [val] at nz
    obtain rfl := axis_support nz
    refine ⟨⟨_,mb,rfl⟩,?_⟩
    obtain ⟨mq,l,r⟩ := split_read c ch.1
    have nn := (local_height_range h good bound hit ch.1 mq l r l).1
    rw [tagged,level_tag,entrance_grade,beginAt]
    rw [logged_nodeTime h good bound hit mh] at time
    dsimp only at time nn
    omega
  · exact (nz (by simp [entrance,eq])).elim

theorem table_graded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (m : p ∈ table s Z t j H prev) :
    Graded s Z t j H p.enter ∧ Graded s Z t j H p.exit := by
  have c := scheduleLog_contacts h good bound hit
  rcases (mem_table c mh).mp m with ⟨_,me,rfl⟩|⟨C,ch,_,_,mem,rfl⟩
  · exact ⟨atom_graded c mh me false,atom_graded c mh me true⟩
  refine ⟨entrance_graded h good bound hit mh ch,?_⟩
  intro w nz
  obtain ⟨⟨z,mz,name⟩,level⟩ := column_support h good bound hit ch.1 (valid C ch) mem nz
  exact ⟨⟨z,ch.2.1.1 mz,name⟩,level⟩

theorem direct_bounded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (m : e ∈ directIds s Z t j H) :
    Bounded (beginAt s Z t j H) (2*t.tick H+1) (direct s Z t j e) := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨mq,l,r⟩ := split_read c mh
  have left := local_height_range h good bound hit mh mq l r (direct_inside c mh m false).1
  have right := local_height_range h good bound hit mh mq l r (direct_inside c mh m true).1
  have pair := direct_levels c mh m
  have time := logged_nodeTime h good bound hit mh
  dsimp only [Bounded,beginAt,direct,atom] at *
  omega

theorem table_bounded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (m : p ∈ table s Z t j H prev) :
    Bounded (beginAt s Z t j H) (2*t.tick H+1) p := by
  have c := scheduleLog_contacts h good bound hit
  rcases (mem_table c mh).mp m with ⟨_,me,rfl⟩|⟨C,ch,_,_,mem,rfl⟩
  · exact direct_bounded h good bound hit mh me
  obtain ⟨lo,hi,a,b,sum⟩ := grades h good bound hit mh ch (valid C ch) mem
  dsimp only [Bounded,materialize]
  rw [entrance_grade]
  exact ⟨a,b,lo,hi,sum⟩

end UMP.HI.PhaseLink.Reduced.Static.Records
