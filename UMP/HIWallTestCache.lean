import UMP.HIWallTestTree
import UMP.HIWallSchedule
import UMP.HIWallRead

/-! # Probe replacement from the actual child-cache invariant

Stage zero is a single physical tip, never looked up in the positive
cache. Positive stage witnesses are valid for the local visibility rule.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {k : ℕ}

theorem Contacts.child_parent (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (i : ↥(wallKids s Z t j H)) :
    ExternalBuds.Child ((setup s Z N).frozen t j).positivePart H i.val := by
  obtain ⟨mi,sub,ne⟩ := kid_data i
  refine ⟨mi,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,?_⟩
  intro K mK lt
  obtain ⟨p,_,x,_⟩ := c.reduced_external_buds.split _ mi
  by_contra no
  have small := (c.src.lam _ cut _ mK _ (sub x) (lt.1 x)).resolve_left no
  have mk : K ∈ lowerWalls s Z t j H :=
    mem_filter.mpr ⟨mK,small,fun eq => no (eq ▸ Subset.rfl)⟩
  exact (Finset.ssubset_iff_subset_ne.mp lt).2 ((mem_filter.mp i.property).2 K mk lt.1)

theorem Contacts.zero_basis (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) :
    StageBasis (wallColumn s Z t j ps H) (localSupport univ H) 0 (fun _ => True) [∅] := by
  obtain ⟨p,m,l,r,_⟩ := c.reduced_external_buds.split _ cut
  obtain ⟨u,e⟩ := local_empty_axis c cut m l r
  let x := Named.tag ((setup s Z N).base p.1) p.1
  have off (z) (ne : z ≠ x) : wallColumn s Z t j ps H ∅ z = 0 := by
    rw [e,Pi.smul_apply,Pi.single_eq_of_ne ne,smul_zero]
  refine StageBasis.singleton ∅ (empty_subset _) rfl x ?_ off ?_
  · rw [e,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    exact u.ne_zero
  · intro R _ num _
    rw [card_eq_zero.mp num]
    exact off

namespace Static

def atLength (row : ℕ → Entry n r N F) (k : ℕ) : List (UMP.Selection n) :=
  if k = 0 then [∅] else (row k).ids

theorem CorrectAt.basis {row : ℕ → Entry n r N F} (prev : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) (le : k ≤ capacity H) :
    StageBasis (wallColumn s Z t j ps H) (localSupport univ H) k (fun _ => True)
      (atLength row k) := by
  by_cases z : k = 0
  · subst k
    exact c.zero_basis cut
  have good := prev k (Nat.pos_of_ne_zero z) le
  have eq (R : UMP.Selection n) (sub : R ⊆ localSupport univ H) (num : R.card = k)
      (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
      Named.LocalTest s Z t j ps H R β ↔ β (wallColumn s Z t j ps H R) ≠ 0 := by
    have all : localSupport R H = R :=
      filter_eq_self.mpr (fun _ m => (mem_filter.mp (sub m)).2)
    rw [Named.localTest_iff,positive_local_column_eq c cut (by rw [all,num];omega)]
  have changed : (row k).Valid (localSupport univ H) k
      (fun R β => β (wallColumn s Z t j ps H R) ≠ 0) := by
    refine ⟨good.actual,good.independent,good.narrow,?_,?_⟩
    · intro R m β
      exact (good.recover R m β).trans (eq R (good.actual R m).1 (good.actual R m).2 β)
    · intro R sub num β nz
      exact good.detect R sub num β ((eq R sub num β).mpr nz)
  rw [atLength,ite_eq_right z]
  exact changed.basis (fun _ _ => Iff.rfl)

/-- A deterministic reader for the unique inherited or ordinary tip.
No defined value on a non-wall is used by the soundness theorem. -/
def lookupTip (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : Node n r N :=
  let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H ∧ q.2 ∉ H
  let B := E.image Prod.fst
  let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
  if m : B.Nonempty then B.min' m else .inr (.inr (0,false))

def atVector (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (row : ℕ → Entry n r N F) (k : ℕ) (R : UMP.Selection n) :
    Node n r N ⊕ Node n r N → F :=
  if k = 0 then
    let tip := lookupTip s Z t j H
    Pi.single (Named.tag ((setup s Z N).base tip) tip) 1
  else (row k).read R

theorem CorrectAt.vector {row : ℕ → Entry n r N F} (prev : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) (le : k ≤ capacity H)
    (m : P ∈ atLength row k) :
    ∃ u : Fˣ, atVector s Z t j H row k P = (u : F) • wallColumn s Z t j ps H P := by
  by_cases z : k = 0
  · subst k
    have eq : P = ∅ := List.mem_singleton.mp m
    subst P
    obtain ⟨p,hp,l,out,_⟩ := c.reduced_external_buds.split _ cut
    let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H ∧ q.2 ∉ H
    let B := E.image Prod.fst
    let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
    have non : B.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hp,l,out⟩)⟩
    obtain ⟨q,mq,qe⟩ := mem_image.mp (Finset.min'_mem _ non)
    obtain ⟨hq,lq,rq⟩ := mem_filter.mp mq
    obtain ⟨u,axis⟩ := local_empty_axis c cut hq lq rq
    refine ⟨u⁻¹,?_⟩
    have tip : lookupTip s Z t j H = q.1 := by
      rw [lookupTip,dite_eq_left non,qe]
    simp [atVector,tip,axis]
  rw [atLength,ite_eq_right z] at m
  have good := prev k (Nat.pos_of_ne_zero z) le
  obtain ⟨sub,num⟩ := good.actual P m
  have all : localSupport P H = P := filter_eq_self.mpr (fun _ q => (mem_filter.mp (sub q)).2)
  rw [atVector,ite_eq_right z,positive_local_column_eq c cut (by rw [all,num];omega)]
  exact good.ray (Named.localTest_iff s Z t j ps H) m

end Static

end UMP.HI.PhaseLink.Reduced

namespace UMP.HI.PhaseLink.Reduced.Named
open UMP.Shell.Contact Face.Stair

variable {V F I : Type} [DecidableEq V] [Field F] [Fintype V] [Fintype I] [DecidableEq I]
    {U : Finset V} {base : V → Bool} {g : Gate V}

theorem full_rescale (h : balance U base g) (A : V → V → F) (sh : V → Bool)
    (β : (V ⊕ V → F) →ₗ[F] F) (G : I → Gate V) {x y : I → V ⊕ V → F}
    (scale : ∀ i, ∃ u : Fˣ, x i = (u : F) • y i) :
    (full_test h A sh β G x).det ≠ 0 ↔ (full_test h A sh β G y).det ≠ 0 := by
  apply Wires.transport _ (panel h G x) (panel h G y) (Equiv.refl _)
  rintro (i|e)
  · obtain ⟨u,eq⟩ := scale i
    refine ⟨u,?_⟩
    change pad V F (x i) = (u : F) • pad V F (y i)
    rw [eq,map_smul]
  · exact ⟨1,(one_smul _ _).symm⟩

end UMP.HI.PhaseLink.Reduced.Named

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {prev : Cache n r N F}

/-- Probe on a family of child records. The chosen records may
depend on the test. This is a mathematical relation rather than a
procedure enumerating products of the child lists. -/
def CachedProbe (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) (P : UMP.Selection n)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) : Prop :=
  let u := s ∆ P
  let g := gate s Z t j u H
  let sh := fun z => g.eligible z && visibleLocal s Z t j H z
  let d := fun i : ↥(wallKids s Z t j H) => (localSupport P i.val).card
  ∃ (a : Named.balance (region s Z t j u) (setup s Z N).base g)
    (Q : ↥(wallKids s Z t j H) → UMP.Selection n),
    (∀ i, Q i ∈ atLength (prev i.val) (d i) ∧ Q i ⊆ localSupport univ i.val ∧
      (Q i).card = d i) ∧
    (Named.full_test a (tightTable s Z t j ps) sh β (kidGate s Z t j u H)
      (fun i => atVector s Z t j i.val (prev i.val) (d i) (Q i))).det ≠ 0

set_option maxHeartbeats 1000000 in
theorem cached_probe (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ∀ C, ExternalBuds.Child ((setup s Z N).frozen t j).positivePart H C →
      CorrectAt s Z t j ps C (prev C))
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (nz : β (wallColumn s Z t j ps H P) ≠ 0) :
    CachedProbe s Z t j ps H prev P β := by
  let I := ↥(wallKids s Z t j H)
  let d (i : I) := (localSupport P i.val).card
  let records (i : I) := atLength (prev i.val) (d i)
  have atChild (i : I) := valid i.val (c.child_parent cut i)
  have le (i : I) : d i ≤ capacity i.val :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  obtain ⟨a,Q,ok,pass⟩ := c.replace_probe cut P β nz (records := records)
    (fun i => (atChild i).basis c (kid_data i).1 (le i))
  refine ⟨a,Q,ok,?_⟩
  let u := s ∆ P
  let g := gate s Z t j u H
  let sh := fun z => g.eligible z && visibleLocal s Z t j H z
  exact (Named.full_rescale a (tightTable s Z t j ps) sh β (kidGate s Z t j u H)
    (x := fun i => atVector s Z t j i.val (prev i.val) (d i) (Q i))
    (y := fun i => wallColumn s Z t j ps i.val (Q i))
    (fun i => (atChild i).vector c (kid_data i).1 (le i) (ok i).1)).mpr pass

end UMP.HI.PhaseLink.Reduced.Static
