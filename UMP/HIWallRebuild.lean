import UMP.HIWallTestCache

/-! # Exact parent test on a real support decoded from the child cache -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open UMP.Shell.Border
namespace Static
variable {prev : Cache n r N F}
    {Q : ↥(wallKids s Z t j H) → UMP.Selection n}

/-- Balance on the entire proper subtree. -/
def BelowOK (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (P : UMP.Selection n) :=
  let u := s ∆ P
  ∀ q ∈ Named.proper (gate s Z t j u H) (cutOrder s Z t j u),
    Named.balance (region s Z t j u) (setup s Z N).base q

omit [Field F] in
theorem balance_restrict {g : Shell.Contact.Gate (Node n r N)}
    (sub : g.H ⊆ C) :
    Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base g ↔
    Named.balance (region s Z t j (s ∆ localSupport P C)) (setup s Z N).base g := by
  have eq : region s Z t j (s ∆ P) ∩ g.H =
      region s Z t j (s ∆ localSupport P C) ∩ g.H := by
    ext z
    simp only [mem_inter]
    exact and_congr_left fun m => by
      have l := restrict_region s (s ∆ P) Z t j C z (sub m)
      rwa [touch_toggle] at l
  simp only [Named.balance,inside,eq]

theorem BelowOK.child (old : BelowOK s Z t j H P) (src : Source h t j ps)
    (i : ↥(wallKids s Z t j H)) :
    Named.balance (region s Z t j (s ∆ localSupport P i.val)) (setup s Z N).base
      (gate s Z t j (s ∆ localSupport P i.val) i.val) := by
  have gateEq := restrict_gate s (s ∆ P) Z t j (Subset.refl i.val)
  rw [touch_toggle] at gateEq
  rw [← gateEq,← balance_restrict (Subset.refl i.val)]
  exact old _ (Named.mem_proper.mpr
    ⟨((src.ordered _).2.2 _).mpr ⟨i.val,(kid_data i).1,rfl⟩,(kid_data i).2⟩)

theorem below_of_children (src : Source h t j ps)
    (alive : ∀ i : ↥(wallKids s Z t j H),
      wallColumn s Z t j ps i.val (localSupport P i.val) ≠ 0) :
    BelowOK s Z t j H P := by
  intro q mq
  obtain ⟨i,sub⟩ := src.kid_cover mq
  rw [balance_restrict sub]
  have below : q ∈ Cuts.below (gate s Z t j (s ∆ P) i.val) (cutOrder s Z t j (s ∆ P)) :=
    Cuts.mem_below.mpr ⟨(Named.mem_proper.mp mq).1,sub⟩
  have eq := (src.ordered (s ∆ P)).below_local i.val
  rw [touch_toggle] at eq
  rw [eq] at below
  exact (Named.read_balance _ _ _ _ _ _ (alive i)).2 q below

/-- The lengths here are exactly the lengths present in the decoded
support. The same child record is used for all choices of probe. -/
def FixedProbe (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) (P : UMP.Selection n)
    (Q : ↥(wallKids s Z t j H) → UMP.Selection n)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) : Prop :=
  let u := s ∆ P
  let g := gate s Z t j u H
  let sh := fun z => g.eligible z && visibleLocal s Z t j H z
  ∃ a : Named.balance (region s Z t j u) (setup s Z N).base g,
    (Named.full_test a (tightTable s Z t j ps) sh β (kidGate s Z t j u H)
      (fun i => atVector s Z t j i.val (prev i.val) (Q i).card (Q i))).det ≠ 0

def ChildrenOK (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) : Prop :=
  ∀ C, ExternalBuds.Child ((setup s Z N).frozen t j).positivePart H C →
    CorrectAt s Z t j ps C (prev C)

theorem ChildrenOK.alive (valid : ChildrenOK s Z t j ps H prev)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (i : ↥(wallKids s Z t j H)) (R : UMP.Selection n)
    (sub : R ⊆ localSupport univ i.val)
    (mem : R ∈ atLength (prev i.val) R.card) :
    wallColumn s Z t j ps i.val R ≠ 0 := by
  obtain ⟨k,eq⟩ := List.mem_iff_get.mp mem
  have nz := ((valid _ (c.child_parent cut i)).basis c (kid_data i).1
    (card_le_card sub)).independent.ne_zero k
  exact eq ▸ nz

theorem fixed_iff (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (same : ∀ i, localSupport P i.val = Q i)
    (listed : ∀ i, Q i ∈ atLength (prev i.val) (Q i).card)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    FixedProbe s Z t j ps H prev P Q β ↔ β (wallColumn s Z t j ps H P) ≠ 0 := by
  have sub (i) : Q i ⊆ localSupport univ i.val := by
    rw [← same i]
    exact filter_subset_filter _ (subset_univ _)
  have bal : BelowOK s Z t j H P := below_of_children c.src
    (fun i => by rw [same]; exact valid.alive c cut i (Q i) (sub i) (listed i))
  have link := c.child_probe cut P β
  dsimp only at link
  dsimp only [BelowOK] at bal
  rw [link,and_iff_right bal]
  apply exists_congr
  intro a
  apply Named.full_rescale
  intro i
  rw [same]
  exact (valid _ (c.child_parent cut i)).vector c (kid_data i).1 (card_le_card (sub i)) (listed i)

end Static
end UMP.HI.PhaseLink.Reduced
