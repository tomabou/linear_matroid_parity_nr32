import UMP.WallPacket
import UMP.WallProbeSideEntries

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-! Physical ports for one local transfer.
The two labels of a direct pair are distinct, all choices share an
entrance, and each child output remembers its saved support or its
placeholder. The invisible helper is not a physical contact. -/

inductive PortID (n r N : ℕ) where
  | atom (i : Fin n) (b : Bool)
  | enter (C : Wall n r N) (k : ℕ)
  | exit (C : Wall n r N) (k : ℕ) (a : Option (UMP.Selection n))
  | helper
  deriving DecidableEq

abbrev End (n r N : ℕ) (F : Type) := Pair n r N F × Bool

def label (x : End n r N F) : PortID n r N :=
  match x.1.owner with
  | .inl i => .atom i x.2
  | .inr C => if x.2 then .exit C x.1.index x.1.support else .enter C x.1.index

def side (x : End n r N F) := if x.2 then x.1.exit else x.1.enter

section
variable (s Z t j H prev)

def port : PortID n r N → Port n r N F
  | .atom i b => atom s Z t j i b
  | .enter K l => entrance s Z t j H K l
  | .exit K l a => (Records.materialize s Z t j H K (prev K) (l,a)).exit
  | .helper => ⟨0,.plain,0⟩

def value (a : PortID n r N) := (port s Z t j H prev a).value

def live : PortID n r N → Bool
  | .atom .. => true
  | .enter K l => decide (l = 1 ∧ lookupTip s Z t j H ∉ K)
  | .exit _ _ a => a.isSome
  | .helper => false

def Present : PortID n r N → Prop
  | .atom i _ => i ∈ directIds s Z t j H
  | .enter K l => Child ((setup s Z N).frozen t j).positivePart H K ∧
      0 < l ∧ l ≤ last K (prev K)
  | .exit K l a => Child ((setup s Z N).frozen t j).positivePart H K ∧
      (l,a) ∈ ladder K (prev K)
  | .helper => True

end

variable {a d : PortID n r N} {x y : End n r N F} {u : Node n r N}
    {w : Node n r N ⊕ Node n r N}

theorem label_spec (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : x.1 ∈ table s Z t j H prev) :
    Present s Z t j H prev (label x) ∧ port s Z t j H prev (label x) = side x := by
  obtain ⟨p,b⟩ := x
  rcases (mem_table c cut).mp m with ⟨i,mi,e⟩|⟨K,ch,l,r,ml,e⟩
  · change direct _ _ _ _ _ = p at e
    subst p
    cases b <;> exact ⟨mi,rfl⟩
  · change Records.materialize _ _ _ _ _ _ _ _ = p at e
    subst p
    cases b
    · exact ⟨⟨ch,(mem_ladder.mp ml).1,(mem_ladder.mp ml).2.1⟩,rfl⟩
    · exact ⟨⟨ch,ml⟩,rfl⟩

theorem value_zero_iff (c : Contacts h t j ps) (valid : ChildrenOK s Z t j ps H prev)
    (m : Present s Z t j H prev a) :
    value s Z t j H prev a = 0 ↔ live s Z t j H a = false := by
  have nz (z : Node n r N) : Records.axis (F := F) s Z z ≠ 0 := by
    intro e
    have := congrFun e (tagged s Z z)
    simp [Records.axis] at this
  cases a with
  | helper => simp [value,port,live]
  | atom i d => exact iff_of_false (nz (.inl (i,d))) (by simp [live])
  | enter K l =>
    by_cases eq : l = 1
    · subst l
      by_cases inside : lookupTip s Z t j H ∈ K
      · simp [value,port,entrance,inside,live]
      · simp [value,port,entrance,inside,live,nz]
    · simp [value,port,entrance,eq,live]
  | exit K l a =>
    obtain ⟨ch,ma⟩ := m
    change column (prev K) l a = 0 ↔ a.isSome = false
    rw [column_zero c ch.1 (valid K ch) ma]
    cases a <;> simp

theorem exit_site {R : UMP.Selection n} (c : Contacts h t j ps)
    (valid : ChildrenOK s Z t j ps H prev)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (ml : (k,some R) ∈ ladder C (prev C)) (nz : (prev C k).read R w ≠ 0) :
    ∃ z ∈ C, w = tagged s Z z ∧ visible s Z t j z = true ∧
      (setup s Z N).height t z = (setup s Z N).height t (lookupTip s Z t j C) + k := by
  obtain ⟨lo,hi,op⟩ := mem_ladder.mp ml
  have b := valid C ch k lo (hi.trans (last_le _ _))
  obtain ⟨sub,num⟩ := b.actual _ (mem_options.mp op)
  obtain ⟨a,eq⟩ := b.ray (Named.localTest_iff s Z t j ps C) (mem_options.mp op)
  have pass : localColumn s Z t j ps C R w ≠ 0 :=
    fun zero => nz (by rw [eq,Pi.smul_apply,zero,smul_zero])
  obtain ⟨z,mz,nm,gate,vis⟩ := localColumn_support pass
  obtain ⟨inside,side⟩ := mem_filter.mp mz
  have insideC := (mem_inter.mp inside).2
  obtain ⟨mq,l,r⟩ := split_read c ch.1
  have ht := local_active_height c ch.1 mq l r insideC gate
  rw [localSupport_of_subset sub,num] at ht
  exact ⟨z,insideC,by rw [tagged,side,nm],vis,ht⟩

private theorem real_visible (c : Contacts h t j ps) (H : Wall n r N) (i : Fin n) (b : Bool) :
    visibleLocal s Z t j H (.inl (i,b)) = true := by
  apply visibleLocal_iff.mpr
  intro p mp eq _
  exact c.src.dummy_disjoint (.inl (i,b)) ⟨p,mp,.inl eq.symm⟩

private theorem bud_visible (c : Contacts h t j ps) (H : Wall n r N)
    (mc : C ∈ cuts s Z t j) :
    visibleLocal s Z t j H (wallBud s Z t j C) = true := by
  apply visibleLocal_iff.mpr
  intro p mp eq _
  have m := (mem_filter.mp (split_read c mc).1).1
  have bad := c.walls.separate _ m p (mem_filter.mp mp).1
  rw [eq] at bad
  exact bad (c.walls.own _ m)

theorem supported (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (m : Present s Z t j H prev a)
    (nz : value s Z t j H prev a w ≠ 0) :
    ∃ z ∈ H, w = tagged s Z z ∧ visibleLocal s Z t j H z = true := by
  cases a with
  | helper => exact (nz rfl).elim
  | atom i b => exact ⟨_,(direct_inside c cut m b).1,axis_support nz,real_visible c H i b⟩
  | enter K l =>
    have on := mt (value_zero_iff c valid m).mpr (fun eq => nz (congrFun eq _))
    obtain ⟨ch,_⟩ := m
    obtain ⟨rfl,out⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false on)
    obtain ⟨_,eq,mz,_⟩ := ordinary c cut ch out
    change (entrance s Z t j H K 1).value w ≠ 0 at nz
    rw [eq] at nz
    exact ⟨_,mz,axis_support nz,bud_visible c H ch.1⟩
  | exit K l opt =>
    obtain ⟨ch,ml⟩ := m
    cases opt with
    | none => exact (nz rfl).elim
    | some R =>
      obtain ⟨z,mz,nm,v,_⟩ := exit_site c valid ch ml nz
      have inH := ch.2.1.1 mz
      exact ⟨z,inH,nm,visible_local_of_global cut inH v⟩

theorem stage_value (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (m : Present s Z t j H prev a)
    (graded : Records.Graded s Z t j H (port s Z t j H prev a))
    (atGrade : (port s Z t j H prev a).grade = beginAt s Z t j H + k) :
    Named.maskedVector (stageMask s Z t j H k) (value s Z t j H prev a) =
      value s Z t j H prev a := by
  have height (z : Node n r N) (mz : z ∈ H) :
      (((setup s Z N).frozen t j).positivePart.level z).toNat =
        (setup s Z N).height t z := by
    change (Model.Status.price j ((setup s Z N).status t z)).toNat = _
    simp [Config.status,c.src.covered _ cut z mz,Model.Status.price]
  funext w
  by_cases nz : value s Z t j H prev a w = 0
  · simp [Named.maskedVector,nz]
  obtain ⟨z,mz,rfl,v⟩ := supported c cut valid m nz
  have eq := (graded _ nz).2.trans atGrade
  rw [tagged,level_tag,height z mz,beginAt,height _ (split_read c cut).2.1] at eq
  have pr : Sum.elim id id (tagged s Z z) = z := by simp [tagged,Named.tag,apply_ite]
  simp [Named.maskedVector,pr,stageMask_inside c cut k mz,eq,v]

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N}

theorem label_stage (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (m : x.1 ∈ table s Z t j H prev) (atGrade : (side x).grade = beginAt s Z t j H + k) :
    Named.maskedVector (stageMask s Z t j H k) (side x).value =
      value s Z t j H prev (label x) := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨present,eq⟩ := label_spec c cut m
  have graded := table_graded h good bound hit cut valid m
  have gr : Records.Graded s Z t j H (side x) := by
    unfold side
    split
    · exact graded.2
    · exact graded.1
  rw [← eq] at gr atGrade ⊢
  exact stage_value c cut valid present gr atGrade

end UMP.HI.PhaseLink.Reduced.Static.Visible
