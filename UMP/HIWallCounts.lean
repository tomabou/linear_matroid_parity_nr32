import UMP.HIWallFamily
import UMP.HIWallMask

/-! # Imbalance and exit height at every descendant of a nonzero cofactor -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open UMP.Shell.Border
variable {x z : Node n r N}

omit [Field F] in
theorem local_meet_side (P X : UMP.Selection n) (C : Finset (Node n r N)) :
    P ∩ localSupport X C = localSupport P C ∩ X := by
  ext i
  simp [localSupport,and_comm,and_left_comm]

theorem Source.below_balance (src : Source h t j ps) (m : C ∈ cuts s Z t j) (sub : C ⊆ H)
    (nz : localColumn s Z t j ps H P ≠ 0) :
    Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base (gate s Z t j (s ∆ P) C) :=
  (Named.read_balance _ _ _ _ _ _ nz).2 _
    (Cuts.mem_below.mpr ⟨((src.ordered _).2.2 _).mpr ⟨C,m,rfl⟩,sub⟩)

/-- The bit equation is independent of any external completion and of which
side is called the counted side. -/
theorem Source.below_count (src : Source h t j ps) (m : C ∈ cuts s Z t j)
    (sub : C ⊆ H) (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ C) (r : q.2 ∉ C)
    (nz : localColumn s Z t j ps H P ≠ 0) (b : Bool) :
    2 * (P ∩ localSupport (sideSet s b) C).card +
        (decide ((setup s Z N).base q.1 = b)).toNat =
      (localSupport P C).card + (decide ((gate s Z t j (s ∆ P) C).b = b)).toNat := by
  have eq := src.region_excess m mq l r (s ∆ P)
  dsimp only at eq
  have same : ((localSupport P C).image (realPair (r := _) (a := N+1))).filter
      (fun u => (setup s Z N).base u.1 = true) = (localSupport P C ∩ s).image realPair := by
    rw [filter_image]
    congr 1
    ext i
    simp [realPair,setup]
  rw [excess_inside,Shell.ChainWidth.side,src.local_interior m,same,
    card_image_of_injective _ realPair_inj,card_image_of_injective _ realPair_inj] at eq
  have bal := src.below_balance m sub nz
  simp only [Named.balance,gate] at bal
  let g := gate s Z t j (s ∆ P) C
  change (inside _ C _ g.b).card = (inside _ C _ (!g.b)).card + 1 at bal
  have main : 2 * (localSupport P C ∩ s).card + ((setup s Z N).base q.1).toNat =
      (localSupport P C).card + g.b.toNat := by
    cases a : g.b <;> rw [a] at bal <;>
      simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] at bal ⊢ <;> omega
  rw [local_meet_side]
  cases b
  · have dif : localSupport P C ∩ (univ \ s) = localSupport P C \ s := by ext; simp
    have div := card_sdiff_add_card_inter (localSupport P C) s
    change 2 * (localSupport P C ∩ (univ \ s)).card + _ = _ + (decide (g.b = false)).toNat
    rw [dif]
    cases u : (setup s Z N).base q.1 <;> cases a : g.b <;> simp [u,a] at main ⊢ <;> omega
  · simpa [sideSet,g] using main

theorem Source.below_pass (src : Source h t j ps) (m : C ∈ cuts s Z t j)
    (sub : C ⊆ H) (mem : z ∈ C)
    (nz : localColumn s Z t j ps H P (tagged s Z z) ≠ 0) :
    (gate s Z t j (s ∆ P) C).b = (setup s Z N).base z ∧
    (gate s Z t j (s ∆ P) C).eligible z = true := by
  obtain ⟨y,my,eq,pass,_⟩ := localColumn_support nz
  have same : z = y := by
    have a := congrArg (Sum.elim id id) eq
    simpa [tagged,Named.tag,apply_ite] using a
  subst y
  obtain ⟨a,d⟩ := pass _ (Cuts.mem_below.mpr
    ⟨((src.ordered _).2.2 _).mpr ⟨C,m,rfl⟩,sub⟩) mem
  exact ⟨a.trans (mem_filter.mp my).2.symm,d⟩

theorem Contacts.eligible_level (c : Contacts h t j ps) (m : C ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ C) (r : q.2 ∉ C)
    (elig : (gate s Z t j (s ∆ P) C).eligible z = true) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.level z = D.level q.1 + (localSupport P C).card := by
  simp only [gate,decide_eq_true_eq] at elig
  obtain ⟨lab,p,mp,lp,rp,ht⟩ := elig
  have same : p = q := (c.reduced_external_buds.unique_split m).unique
    ⟨mp,fun cr => rp (cr.mp lp)⟩ ⟨mq,fun cr => r (cr.mp l)⟩
  rw [same,c.src.local_interior m P,card_image_of_injective _ realPair_inj] at ht
  change Model.Status.price j ((setup s Z N).status t z) =
    Model.Status.price j ((setup s Z N).status t q.1) + _
  simp [status,lab,c.src.covered C m _ l,Model.Status.price,ht]

end UMP.HI.PhaseLink.Reduced
