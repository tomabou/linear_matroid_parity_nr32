import UMP.HIShellStagePassBuds

/-! # Canonical positive edge of an internal retained pair -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

/-- Choose the largest wall separating the tip and bud, then its actual parent.
This depends only on the retained pair, not a particular cofactor or test. -/
structure BudEdge (H : ↥(maxima s Z t j)) (q : Node n r N × Node n r N) where
  child : Finset (Node n r N)
  parent : Finset (Node n r N)
  small : child ∈ cuts s Z t j
  large : parent ∈ cuts s Z t j
  below : parent ⊆ H.val
  tip : q.1 ∈ child
  out : q.2 ∉ child
  link : ((setup s Z N).frozen t j).positivePart.Parent child parent
  common : ((setup s Z N).frozen t j).positivePart.LCA q.1 q.2 parent

noncomputable def Contacts.budEdge (c : Contacts h t j ps)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H.val) (r : q.2 ∈ H.val) :
    BudEdge H q := by
  classical
  apply Classical.choice
  let I := (cuts s Z t j).filter fun J => q.1 ∈ J ∧ q.2 ∉ J
  have ex : I.Nonempty := by
    obtain ⟨J,m,_,a,d⟩ := c.internal_descendant H mq l r
    exact ⟨J,mem_filter.mpr ⟨m,a,d⟩⟩
  obtain ⟨C,mc,big⟩ := I.exists_max_image card ex
  obtain ⟨mC,u,v⟩ := mem_filter.mp mc
  have lam := c.reduced_external_buds.tree
  have strict : ∀ J ∈ cuts s Z t j, q.1 ∈ J → q.2 ∈ J → C ⊂ J := by
    intro J m a d
    have ne : ¬ J ⊆ C := fun inc => v (inc d)
    exact ⟨(lam C mC J m _ u a).resolve_right ne,ne⟩
  have inc := strict H.val (mem_filter.mp H.property).1 l r
  rcases lam.top_or_parent (show C.Nonempty from ⟨_,u⟩) with top|⟨K,mK,par⟩
  · exact (inc.2 (top H.val (mem_filter.mp H.property).1 inc.1).symm.subset).elim
  have uk := par.1.1 u
  have vk : q.2 ∈ K := by
    by_contra no
    exact (not_le.mpr (card_lt_card par.1)) (big K (mem_filter.mpr ⟨mK,uk,no⟩))
  exact ⟨⟨C,K,mC,mK,par.2 _ (mem_filter.mp H.property).1 inc,u,v,par,
    mK,uk,vk,fun J m a d => par.2 _ m (strict J m a d)⟩⟩

omit [Field F] in
theorem BudEdge.gap (e : BudEdge H q) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.nodeTime e.child + 2 ≤ D.nodeTime e.parent := by
  intro D
  have p : 0 < D.weight e.child := (mem_filter.mp e.small).2
  have a : D.nodeTime e.child = D.nodeTime e.parent - 2 * D.weight e.child :=
    e.link.time e.small
  omega

theorem BudEdge.deadline (e : BudEdge H q) (src : Source h t j ps)
    (mq : q ∈ keptPairs s Z t j) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.level q.1 + D.level q.2 = D.nodeTime e.parent := by
  intro D
  rw [← e.common.time]
  exact sub_eq_zero.mp (src.dummy_labels.2 q mq)

omit [Field F] in
theorem localSupport_mono (X : UMP.Selection n) (sub : C ⊆ K) :
    localSupport X C ⊆ localSupport X K := by
  intro i m
  obtain ⟨a,d,md⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,d,sub md⟩

theorem BudEdge.position (c : Contacts h t j ps) {p}
    (e : BudEdge H q) (f : BudEdge H p)
    (mq : q ∈ keptPairs s Z t j) (mp : p ∈ keptPairs s Z t j) (ne : q ≠ p)
    (X : UMP.Selection n) :
    localSupport X e.parent ⊆ localSupport X f.child ∨
    localSupport X f.parent ⊆ localSupport X e.child ∨
    Disjoint (localSupport X e.child) (localSupport X f.child) := by
  have distinct : e.child ≠ f.child := by
    intro eq
    apply ne
    exact (c.reduced_external_buds.unique_split e.small).unique
      ⟨mq,fun cr => e.out (cr.mp e.tip)⟩
      ⟨mp,by rw [eq]; exact fun cr => f.out (cr.mp f.tip)⟩
  by_cases h₁ : e.child ⊆ f.child
  · exact .inl (localSupport_mono _ (e.link.2 _ f.small
      (Finset.ssubset_iff_subset_ne.mpr ⟨h₁,distinct⟩)))
  by_cases h₂ : f.child ⊆ e.child
  · exact .inr (.inl (localSupport_mono _ (f.link.2 _ e.small
      (Finset.ssubset_iff_subset_ne.mpr ⟨h₂,distinct.symm⟩))))
  refine .inr (.inr (disjoint_left.mpr ?_))
  intro i a d
  obtain ⟨x,mx⟩ := (mem_filter.mp a).2
  obtain ⟨y,my⟩ := (mem_filter.mp d).2
  exact h₂ ((c.src.lam _ e.small _ f.small _ ((c.src.real_complete e.small i x).mp mx)
    ((c.src.real_complete f.small i y).mp my)).resolve_left h₁)

end UMP.HI.PhaseLink.Reduced
