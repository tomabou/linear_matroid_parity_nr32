import UMP.WallVisibleNames

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-! Independence of the physical endpoint family. All lengths can be
considered together. Inside one child, different lengths have disjoint
coordinate support. Within a single length, independence comes from
the saved basis and does not require pairwise disjoint coordinates. -/

variable {a d : PortID n r N} {w : Node n r N ⊕ Node n r N}

/-- Direct endpoints and first buds have singleton blocks. Child exits
at a fixed length form one possibly overlapping block. -/
def block : PortID n r N → PortID n r N ⊕ (Wall n r N × ℕ)
  | .exit K l _ => .inr (K,l)
  | i => .inl i

private theorem atom_bud (c : Contacts h t j ps)
    {i : Fin n} {b : Bool} (ch : Child ((setup s Z N).frozen t j).positivePart H C) :
    Sum.inl (i,b) ≠ wallBud s Z t j C := by
  intro he
  exact c.src.dummy_disjoint (.inl (i,b)) ⟨_,(split_read c ch.1).1,.inr he⟩

private theorem bud_eq (c : Contacts h t j ps)
    {K : Wall n r N} (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (kh : Child ((setup s Z N).frozen t j).positivePart H K)
    (eq : wallBud s Z t j C = wallBud s Z t j K) : C = K := by
  have same := c.reduced_external_buds.unique _ (split_read c ch.1).1 _
    (split_read c kh.1).1 eq
  exact c.reduced_external_buds.child_unique ch kh (split_read c ch.1).2.1
    ((congrArg Prod.fst same).symm ▸ (split_read c kh.1).2.1)

private theorem tag_eq {u v : Node n r N} (eq : tagged s Z u = tagged s Z v) :
    u = v := by
  have drop (x : Node n r N) : Sum.elim id id (tagged s Z x) = x := by
    simp [tagged,Named.tag,apply_ite]
  exact (drop u).symm.trans ((congrArg (Sum.elim id id) eq).trans (drop v))

private theorem enter_nz (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (m : Present s Z t j H prev (.enter C k))
    (nz : value s Z t j H prev (.enter C k) w ≠ 0) :
    k = 1 ∧ w = tagged s Z (wallBud s Z t j C) ∧
      ∀ J, Child ((setup s Z N).frozen t j).positivePart H J → wallBud s Z t j C ∉ J := by
  have on := mt (value_zero_iff c valid m).mpr (fun eq => nz (congrFun eq _))
  obtain ⟨rfl,out⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false on)
  obtain ⟨_,eq,_,direct,_⟩ := ordinary c cut m.1 out
  change (entrance s Z t j H C 1).value w ≠ 0 at nz
  rw [eq] at nz
  exact ⟨rfl,axis_support nz,direct⟩

private theorem exit_nz {opt : Option (UMP.Selection n)} (c : Contacts h t j ps)
    (valid : ChildrenOK s Z t j ps H prev) (m : Present s Z t j H prev (.exit C k opt))
    (nz : value s Z t j H prev (.exit C k opt) w ≠ 0) :
    ∃ z ∈ C, w = tagged s Z z ∧
      (setup s Z N).height t z = (setup s Z N).height t (lookupTip s Z t j C) + k := by
  cases opt with
  | none => exact (nz rfl).elim
  | some R =>
    obtain ⟨z,mz,nm,_,ht⟩ := exit_site c valid m.1 m.2 nz
    exact ⟨z,mz,nm,ht⟩

theorem same_block (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (ma : Present s Z t j H prev a) (md : Present s Z t j H prev d)
    (na : value s Z t j H prev a w ≠ 0) (nd : value s Z t j H prev d w ≠ 0) :
    block a = block d := by
  cases a with
  | helper => exact (na rfl).elim
  | atom i b =>
    have eq : w = tagged s Z (.inl (i,b)) := axis_support na
    cases d with
    | helper => exact (nd rfl).elim
    | atom q f =>
      have same : w = tagged s Z (.inl (q,f)) := axis_support nd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (tag_eq (eq.symm.trans same)))
      rfl
    | enter K l =>
      obtain ⟨_,same,_⟩ := enter_nz c cut valid md nd
      exact (atom_bud c md.1 (tag_eq (eq.symm.trans same))).elim
    | exit K l opt =>
      obtain ⟨z,mz,same,_⟩ := exit_nz c valid md nd
      have e := tag_eq (eq.symm.trans same)
      exact ((direct_inside c cut ma b).2 _ md.1 (e.symm ▸ mz)).elim
  | enter C k =>
    obtain ⟨rfl,eq,direct⟩ := enter_nz c cut valid ma na
    cases d with
    | helper => exact (nd rfl).elim
    | atom q f =>
      have same : w = tagged s Z (.inl (q,f)) := axis_support nd
      exact (atom_bud c ma.1 (tag_eq (same.symm.trans eq))).elim
    | enter K l =>
      obtain ⟨rfl,same,_⟩ := enter_nz c cut valid md nd
      have e := bud_eq c ma.1 md.1 (tag_eq (eq.symm.trans same))
      subst K
      rfl
    | exit K l opt =>
      obtain ⟨z,mz,same,_⟩ := exit_nz c valid md nd
      have e := tag_eq (eq.symm.trans same)
      exact (direct _ md.1 (e.symm ▸ mz)).elim
  | exit C k opt =>
    obtain ⟨u,mu,eq,ht⟩ := exit_nz c valid ma na
    cases d with
    | helper => exact (nd rfl).elim
    | atom q f =>
      have same : w = tagged s Z (.inl (q,f)) := axis_support nd
      have e := tag_eq (eq.symm.trans same)
      exact ((direct_inside c cut md f).2 _ ma.1 (e ▸ mu)).elim
    | enter K l =>
      obtain ⟨_,same,direct⟩ := enter_nz c cut valid md nd
      have e := tag_eq (eq.symm.trans same)
      exact (direct _ ma.1 (e ▸ mu)).elim
    | exit K l alt =>
      obtain ⟨z,mz,same,ht'⟩ := exit_nz c valid md nd
      have e := tag_eq (eq.symm.trans same)
      subst z
      have f := c.reduced_external_buds.child_unique ma.1 md.1 mu mz
      subst K
      have len := Nat.add_left_cancel (ht.symm.trans ht')
      subst l
      rfl

variable {W : Type} {v : W → PortID n r N}

private theorem real_axis (eq : block a = .inl d) : a = d := by
  cases a <;> simp [block] at eq <;> exact eq

omit [Field F] in
private theorem real_slot (eq : block a = .inr (C,k))
    (m : Present s Z t j H prev a) (on : live s Z t j H a = true) :
    Child ((setup s Z N).frozen t j).positivePart H C ∧ 0 < k ∧ k ≤ capacity C ∧
    ∃ q : Fin (prev C k).ids.length, a = .exit C k (some ((prev C k).ids.get q)) := by
  cases a with
  | helper | enter | atom => contradiction
  | exit K l opt =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
    cases opt with
    | none => contradiction
    | some R =>
      obtain ⟨lo,hi,op⟩ := mem_ladder.mp m.2
      obtain ⟨q,eq⟩ := List.mem_iff_get.mp (mem_options.mp op)
      exact ⟨m.1,lo,hi.trans (last_le _ _),q,by rw [eq]⟩

private theorem bundle_independent (valid : ChildrenOK s Z t j ps H prev)
    (uniq : Function.Injective v)
    (info : ∀ i, Present s Z t j H prev (v i) ∧ live s Z t j H (v i) = true ∧
      block (v i) = .inr (C,k)) :
    LinearIndependent F (fun i => value s Z t j H prev (v i)) := by
  cases isEmpty_or_nonempty W with
  | inl empty => exact linearIndependent_empty_type
  | inr full =>
    obtain ⟨b⟩ := full
    have slots (i : W) := real_slot (info i).2.2 (info i).1 (info i).2.1
    obtain ⟨ch,lo,hi,_⟩ := slots b
    choose q hq using fun i => (slots i).2.2.2
    have qinj : Function.Injective q := by
      intro i a eq
      exact uniq (by rw [hq i,hq a,eq])
    have vals : (fun i => value s Z t j H prev (v i)) =
        (fun i => (prev C k).read ((prev C k).ids.get (q i))) := by
      funext i
      rw [hq i]
      rfl
    rw [vals]
    exact (valid _ ch k lo hi).independent.comp q qinj

/-- Visible columns at any set of distinct listed physical names are
independent, even if the set mixes grades or includes gaps. -/
theorem displays [Fintype W] (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (uniq : Function.Injective v)
    (info : ∀ i, Present s Z t j H prev (v i)) :
    Traversal.Displays (fun i => live s Z t j H (v i)) (fun i => value s Z t j H prev (v i)) := by
  refine Traversal.Displays.of_blocks (fun i => block (v i))
    (fun i => (value_zero_iff c valid (info i)).mpr)
    (fun i d _ => same_block c cut valid (info i) (info d)) ?_
  rintro (a|⟨C,k⟩)
  · let I := {i : {w // live s Z t j H (v w) = true} // block (v i.val) = .inl a}
    have one : Subsingleton I := by
      refine ⟨fun i d => Subtype.ext (Subtype.ext (uniq ?_))⟩
      exact (real_axis i.property).trans (real_axis d.property).symm
    apply (linearIndependent_subsingleton_index_iff _).mpr
    intro i eq
    have off := (value_zero_iff c valid (info i.val.val)).mp eq
    exact Bool.noConfusion (i.val.property.symm.trans off)
  · let I := {i : {w // live s Z t j H (v w) = true} // block (v i.val) = .inr (C,k)}
    let q := fun i : I => v i.val.val
    have inject : Function.Injective q :=
      fun _ _ eq => Subtype.ext (Subtype.ext (uniq eq))
    exact bundle_independent (W := I) (v := q) (C := C) (k := k) valid inject
      (fun i => ⟨info i.val.val,i.val.property,i.property⟩)

end UMP.HI.PhaseLink.Reduced.Static.Visible
