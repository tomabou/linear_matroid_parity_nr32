import UMP.HIReducedColumnTransfer
import UMP.HIShellGroupCount

/-!
# Projection at an arbitrary positive wall

A tip crossing the chosen wall can be hidden by a larger wall. This is
the only discrepancy between the two projections. Self-admission rules
it out for a nonempty local real support, even on a singular proposal.
Neither mask is used in the rectangle itself.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {x : Node n r N} {e : Node n r N × Node n r N}

def visibleLocal (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Finset (Node n r N)) (z : Node n r N) : Bool :=
  decide (∀ p ∈ keptPairs s Z t j, p.1 = z → p.2 ∉ H)

noncomputable def wallColumn (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Frozen.Pivot (Node n r N)))
    (H : Finset (Node n r N)) (P : UMP.Selection n) : Node n r N ⊕ Node n r N → F :=
  let u := s ∆ P
  let g := gate s Z t j u H
  Named.read (region s Z t j u) (setup s Z N).base g (Cuts.below g (cutOrder s Z t j u))
    (tightTable s Z t j ps) (visibleLocal s Z t j H)

omit [Field F] in
theorem visibleLocal_iff :
    visibleLocal s Z t j H x = true ↔
      ∀ p ∈ keptPairs s Z t j, p.1 = x → p.2 ∉ H :=
  decide_eq_true_iff

omit [Field F] in
theorem global_visible_iff :
    visible s Z t j x = true ↔
      ∀ K ∈ maxima s Z t j, x ∈ K → ∀ p ∈ keptPairs s Z t j, p.1 = x → p.2 ∉ K :=
  by simp only [visible,decide_eq_true_eq]

omit [Field F] in
theorem visible_local_of_global (m : H ∈ cuts s Z t j) (hx : x ∈ H)
    (ok : visible s Z t j x = true) : visibleLocal s Z t j H x = true := by
  obtain ⟨K,mK,top,sub⟩ := ExternalBuds.top_over m
  refine visibleLocal_iff.mpr ?_
  have yes := global_visible_iff.mp ok
  exact fun p hp eq bud => yes K (mem_filter.mpr ⟨mK,top⟩) (sub hx) p hp eq (sub bud)

theorem visible_disagreement_is_split_tip (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ H) (r : e.2 ∉ H)
    (hx : x ∈ H) (diff : visibleLocal s Z t j H x ≠ visible s Z t j x) : x = e.1 := by
  have no : visible s Z t j x ≠ true :=
    fun v => diff ((visible_local_of_global m hx v).trans v.symm)
  have yes : visibleLocal s Z t j H x = true :=
    Bool.eq_true_of_not_eq_false fun v => diff (v.trans (Bool.eq_false_iff.mpr no).symm)
  have keep := visibleLocal_iff.mp yes
  by_contra ne
  apply no
  apply global_visible_iff.mpr
  intro K _ _ p mp eq _
  have a : p = e := (c.reduced_external_buds.unique_split m).unique
    ⟨mp,fun cr => keep p mp eq (cr.mp (eq.symm ▸ hx))⟩ ⟨me,fun cr => r (cr.mp l)⟩
  exact ne (eq.symm.trans (congrArg Prod.fst a))

theorem Source.local_interior (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    (P : UMP.Selection n) :
    Frozen.interior H ((touched s (s ∆ P)).image realPair) =
      (localSupport P H).image realPair := by
  rw [touch_toggle,restrict_interior P (Subset.refl H),Frozen.interior,filter_eq_self]
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨d,hd⟩ := (mem_filter.mp hi).2
  have a := (src.real_complete m i d).mp hd
  exact ⟨a,(src.real_complete m i true).mpr a⟩

theorem local_gate_self (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    (v : UMP.Selection n) :
    gate s Z t j v H ∈ Cuts.below (gate s Z t j v H) (cutOrder s Z t j v) :=
  Cuts.mem_below.mpr ⟨((src.ordered v).2.2 _).mpr ⟨H,m,rfl⟩,Subset.rfl⟩

/-- The count here is local even when the support has entries outside the wall. -/
theorem local_active_height (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ H) (r : e.2 ∉ H)
    {b : Bool} (hx : x ∈ H)
    (pass : Cuts.passes (Cuts.below (gate s Z t j (s ∆ P) H) (cutOrder s Z t j (s ∆ P))) b x) :
    (setup s Z N).height t x = (setup s Z N).height t e.1 + (localSupport P H).card := by
  have elig := (pass _ (local_gate_self c.src m (s ∆ P)) hx).2
  simp only [gate,decide_eq_true_eq] at elig
  obtain ⟨_,p,mp,lp,rp,ht⟩ := elig
  have eq : p = e := (c.reduced_external_buds.unique_split m).unique
    ⟨mp,fun cr => rp (cr.mp lp)⟩ ⟨me,fun cr => r (cr.mp l)⟩
  rw [eq,c.src.local_interior m P,card_image_of_injective _ realPair_inj] at ht
  exact ht

theorem positive_exit_ne_split_tip (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ H) (r : e.2 ∉ H)
    (pos : 0 < (localSupport P H).card) {b : Bool} (hx : x ∈ H)
    (pass : Cuts.passes (Cuts.below (gate s Z t j (s ∆ P) H) (cutOrder s Z t j (s ∆ P))) b x) :
    x ≠ e.1 := by
  have ht := local_active_height c m me l r hx pass
  rintro rfl
  omega

theorem positive_local_keep_eq (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (pos : 0 < (localSupport P H).card) :
    let U := region s Z t j (s ∆ P)
    let g := gate s Z t j (s ∆ P) H
    let l := Cuts.below g (cutOrder s Z t j (s ∆ P))
    ∀ h : Named.balance U (setup s Z N).base g,
      Named.keep U (setup s Z N).base g l (visibleLocal s Z t j H) h =
        Named.keep U (setup s Z N).base g l (visible s Z t j) h := by
  intro U g l bal
  obtain ⟨p,mp,lp,rp,_⟩ := c.src.dummy_labels.1 H m
  funext i
  let z := Named.large U (setup s Z N).base g bal i
  have hz : z ∈ H :=
    (mem_inter.mp (mem_filter.mp (Named.idx U (setup s Z N).base g bal i).property).1).2
  change (Cuts.mark l g.b z && visibleLocal s Z t j H z) =
    (Cuts.mark l g.b z && visible s Z t j z)
  cases a : Cuts.mark l g.b z with
  | false => rfl
  | true =>
    have ne := positive_exit_ne_split_tip c m mp lp rp pos hz ((Cuts.mark_true _ _).mp a)
    rw [show visibleLocal s Z t j H z = visible s Z t j z from by_contra fun diff =>
      ne (visible_disagreement_is_split_tip c m mp lp rp hz diff)]

theorem positive_local_column_eq (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (pos : 0 < (localSupport P H).card) :
    wallColumn s Z t j ps H P = localColumn s Z t j ps H P := by
  simp only [wallColumn,localColumn,Named.read,positive_local_keep_eq c m pos]

end UMP.HI.PhaseLink.Reduced
