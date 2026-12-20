import UMP.HIWallMaskEmpty

/-!
# The unique inherited position in the positive cut tree

Classify every direct auxiliary position in a wall. The split tip is a
direct position or is inherited by a unique child. Every other direct
auxiliary position is the bud of a unique ordinary child.
-/

namespace UMP.HI.Reverse.ExternalBuds
open Frozen Finset

variable {V : Type} {D : Chart V} {P : Finset (V × V)} {H C J : Finset V}
    {e p : V × V} {x : V}

def Child (D : Chart V) (H C : Finset V) : Prop :=
  C ∈ D.cuts ∧ D.Parent C H

def Split (P : Finset (V × V)) (H : Finset V) (p : V × V) : Prop :=
  p ∈ P ∧ p.1 ∈ H ∧ p.2 ∉ H

theorem split_unique (a : ExternalBuds D P) (m : H ∈ D.cuts)
    (l : Split P H p) (r : Split P H e) : p = e :=
  (a.unique_split m).unique ⟨l.1,fun cr => l.2.2 (cr.mp l.2.1)⟩
    ⟨r.1,fun cr => r.2.2 (cr.mp r.2.1)⟩

theorem child_unique (a : ExternalBuds D P) (c : Child D H C) (j : Child D H J)
    (cx : x ∈ C) (jx : x ∈ J) : C = J := by
  by_contra ne
  rcases a.tree C c.1 J j.1 x cx jx with l|r
  · exact j.2.1.2 (c.2.2 J j.1 (Finset.ssubset_iff_subset_ne.mpr ⟨l,ne⟩))
  · exact c.2.1.2 (j.2.2 C c.1 (Finset.ssubset_iff_subset_ne.mpr ⟨r,Ne.symm ne⟩))

theorem child_over (a : ExternalBuds D P) (m : H ∈ D.cuts) (c : C ∈ D.cuts) (sub : C ⊂ H) :
    ∃ J, Child D H J ∧ C ⊆ J := by
  classical
  let S := D.cuts.filter fun K => C ⊆ K ∧ K ⊂ H
  have nonempty : S.Nonempty := ⟨C,mem_filter.mpr ⟨c,Subset.rfl,sub⟩⟩
  obtain ⟨J,mj,big⟩ := S.exists_max_image card nonempty
  obtain ⟨j,subj,jh⟩ := mem_filter.mp mj
  refine ⟨J,⟨j,jh,?_⟩,subj⟩
  intro K k jk
  obtain ⟨q,_,u,_⟩ := a.split J j
  by_contra no
  have kh := (a.tree H m K k _ (jh.1 u) (jk.1 u)).resolve_left no
  exact (not_le.mpr (card_lt_card jk)) (big K
    (mem_filter.mpr ⟨k,Subset.trans subj jk.1,kh,no⟩))

theorem inherited_iff (a : ExternalBuds D P) (m : H ∈ D.cuts)
    (c : Child D H C) (par : Split P H e) (ch : Split P C p) :
    (p = e ↔ e.1 ∈ C) ∧ (p = e ↔ p.2 ∉ H) := by
  constructor
  · exact ⟨fun eq => eq ▸ ch.2.1,fun hc => a.split_unique c.1 ch
      ⟨par.1,hc,fun h => par.2.2 (c.2.1.1 h)⟩⟩
  · exact ⟨fun eq => eq.symm ▸ par.2.2,fun out => a.split_unique m
      ⟨ch.1,c.2.1.1 ch.2.1,out⟩ par⟩

theorem inherited_position (a : ExternalBuds D P) (par : Split P H e) :
    (∀ C, Child D H C → e.1 ∉ C) ∨ ∃! C, Child D H C ∧ Split P C e := by
  by_cases h : ∀ C, Child D H C → e.1 ∉ C
  · exact .inl h
  push Not at h
  obtain ⟨J,j,hj⟩ := h
  exact .inr ⟨J,⟨j,par.1,hj,fun h => par.2.2 (j.2.1.1 h)⟩,
    fun _ mc => a.child_unique mc.1 j mc.2.2.1 hj⟩

theorem ordinary_position (a : ExternalBuds D P) (m : H ∈ D.cuts)
    (c : Child D H C) (par : Split P H e) (ch : Split P C p) (ne : p ≠ e) :
    p.2 ∈ H ∧ (∀ J, Child D H J → p.2 ∉ J) ∧ D.LCA p.1 p.2 H := by
  have mem : p.2 ∈ H := by_contra fun out => ne ((a.inherited_iff m c par ch).2.mpr out)
  refine ⟨mem,?_,m,c.2.1.1 ch.2.1,mem,?_⟩
  · intro J j bud
    have eq := a.child_unique j c (a.bud_inside j.1 ch.1 bud) ch.2.1
    exact ch.2.2 (eq ▸ bud)
  intro J mj u v
  have no : ¬ J ⊆ C := fun h => ch.2.2 (h v)
  exact c.2.2 J mj ⟨(a.tree _ c.1 _ mj _ ch.2.1 u).resolve_right no,no⟩

theorem internal_child (a : ExternalBuds D P) (m : H ∈ D.cuts) (mp : p ∈ P)
    (v : p.2 ∈ H) : ∃! C, Child D H C ∧ p.1 ∈ C := by
  obtain ⟨J,mj,split⟩ := a.useful _ mp
  have u : p.1 ∈ J := by_contra fun no =>
    split ⟨fun h => (no h).elim,a.bud_inside mj mp⟩
  have out : ¬ H ⊆ J := fun h => split ⟨fun _ => h v,fun _ => u⟩
  have sub := (a.tree H m J mj _ (a.bud_inside m mp v) u).resolve_left out
  obtain ⟨C,c,jc⟩ := a.child_over m mj ⟨sub,out⟩
  exact ⟨C,⟨c,jc u⟩,fun _ h => a.child_unique h.1 c h.2 (jc u)⟩

theorem direct_iff (a : ExternalBuds D P) (m : H ∈ D.cuts) (par : Split P H e)
    (mx : x ∈ H) (aux : ∃ p ∈ P, x = p.1 ∨ x = p.2) :
    (∀ C, Child D H C → x ∉ C) ↔
      (x = e.1 ∧ ∀ C, Child D H C → e.1 ∉ C) ∨
      ∃ C, Child D H C ∧ ∃ p, Split P C p ∧ p ≠ e ∧ x = p.2 := by
  constructor
  · intro direct
    obtain ⟨p,mp,rfl|rfl⟩ := aux
    · have out : p.2 ∉ H := by
        intro inH
        obtain ⟨C,⟨c,u⟩,_⟩ := a.internal_child m mp inH
        exact direct C c u
      have eq := a.split_unique m (show Split P H p from ⟨mp,mx,out⟩) par
      exact .inl ⟨congrArg Prod.fst eq,eq ▸ direct⟩
    · obtain ⟨C,⟨c,u⟩,_⟩ := a.internal_child m mp mx
      exact .inr ⟨C,c,p,⟨mp,u,direct C c⟩,fun eq => par.2.2 (eq ▸ mx),rfl⟩
  · rintro (⟨rfl,d⟩|⟨C,c,p,ch,ne,rfl⟩)
    · exact d
    · exact (a.ordinary_position m c par ch ne).2.1

end UMP.HI.Reverse.ExternalBuds

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Finset (Node n r N)} {e p : Node n r N × Node n r N}

/-- A single slot carries both empty reports up to units. At most one
child can be represented by this slot. -/
theorem inherited_anchor (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (par : Split (keptPairs s Z t j) H e)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C) (u : e.1 ∈ C) :
    Split (keptPairs s Z t j) C e ∧
    (∀ J, Child ((setup s Z N).frozen t j).positivePart H J → e.1 ∈ J → J = C) ∧
    ∃ v : Fˣ, wallColumn s Z t j ps C ∅ = (v : F) • wallColumn s Z t j ps H ∅ := by
  have out : e.2 ∉ C := fun a => par.2.2 (ch.2.1.1 a)
  obtain ⟨w,hw⟩ := local_empty_axis c m par.1 par.2.1 par.2.2
  obtain ⟨d,hd⟩ := local_empty_axis c ch.1 par.1 u out
  refine ⟨⟨par.1,u,out⟩,fun _ mj hj => c.reduced_external_buds.child_unique mj ch hj u,
    d*w⁻¹,?_⟩
  rw [hw,hd,smul_smul,← Units.val_mul,mul_assoc,inv_mul_cancel,mul_one]

theorem ordinary_anchor (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (par : Split (keptPairs s Z t j) H e)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (sp : Split (keptPairs s Z t j) C p) (ne : p ≠ e) :
    let D := ((setup s Z N).frozen t j).positivePart
    p.2 ∈ H ∧ (∀ J, Child D H J → p.2 ∉ J) ∧
    D.level p.1 + D.level p.2 = D.nodeTime H ∧
    (∀ y ∉ C, Adj (tightTable s Z t j ps) p.1 y ↔ y = p.2) ∧
    visibleLocal s Z t j H p.1 = false := by
  intro D
  obtain ⟨inside,direct,lca⟩ := c.reduced_external_buds.ordinary_position m ch par sp ne
  refine ⟨inside,direct,?_,fun y hy => c.tight.exact (c.src.own sp.1) ch.1 sp.1 sp.2.1 hy,
    Bool.eq_false_iff.mpr (fun ok => visibleLocal_iff.mp ok _ sp.1 rfl inside)⟩
  rw [← lca.time]
  exact sub_eq_zero.mp (c.src.dummy_labels.2 _ sp.1)

end UMP.HI.PhaseLink.Reduced
