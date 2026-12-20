import UMP.HIReducedFrameSkew
import UMP.ShellBorderGates

/-! # A single cofactor block for all maximal positive cuts at a hit

Mask every edge at its original endpoints before forming any internal
cofactor. The smaller cuts govern the mask but do not add columns.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 512
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

open UMP.Shell.Border

/-- When testing a recorded family of cuts, iterate over the family.
The general finite-type instance can enumerate all vertex subsets. -/
scoped instance (priority := high) cutFamilyAll {α : Type} {l : Finset (Finset α)}
    {p : ∀ K ∈ l, Prop} [∀ (K) (h : K ∈ l), Decidable (p K h)] :
    Decidable (∀ K, ∀ h : K ∈ l, p K h) :=
  Finset.decidableDforallFinset

abbrev maxima (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) :=
  let D := (setup s Z N).frozen t j |>.positivePart
  D.cuts.filter fun H => ∀ K ∈ D.cuts, H ⊆ K → H = K

omit [Field F] in
theorem maxima_at_cuts (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) :
    maxima s Z t j = @Finset.filter _ (fun H => ∀ K ∈ cuts s Z t j, H ⊆ K → H = K)
      (fun H => Finset.decidableDforallFinset (s := cuts s Z t j)
        (p := fun K _ => H ⊆ K → H = K)) (cuts s Z t j) := by
  rfl

def outerGate (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) (i : ↥(maxima s Z t j)) :=
  gate s Z t j v i.val

theorem Source.disjoint (src : Source h t j ps) (v : UMP.Selection n)
    (i q : ↥(maxima s Z t j)) (ne : i ≠ q) :
    Disjoint (outerGate s Z t j v i).H (outerGate s Z t j v q).H := by
  obtain ⟨mi,topi⟩ := mem_filter.mp i.property
  obtain ⟨mq,topq⟩ := mem_filter.mp q.property
  apply disjoint_left.mpr
  intro z zi zq
  rcases src.lam _ mi _ mq z zi zq with s|s
  · exact ne (Subtype.ext (topi _ mq s))
  · exact ne (Subtype.ext (topq _ mi s).symm)

def Passes (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n)
    {I : Type} [Fintype I] [DecidableEq I] (L : Frozen.Selection (Node n r N) I) : Prop :=
  ∃ bal : ∀ H ∈ cuts s Z t j, (gate s Z t j v H).Balanced L.row L.col,
    (Cuts.condensed (outerGate s Z t j v) L.row L.col
      (fun i => bal i.val (mem_filter.mp i.property).1)
      (L.minor (masked s Z t j ps v))).det ≠ 0

theorem Frame.passes (f : Frame h t j ps v W a L B) :
    Completed A v W ↔ Passes s Z t j ps v L := by
  obtain ⟨l,ord⟩ := f.src.order v
  let G := outerGate s Z t j v
  have mem (i) : G i ∈ l :=
    (ord.2.2 _).mpr ⟨i.val,(mem_filter.mp i.property).1,rfl⟩
  rw [← f.test,← f.tight_det,Cuts.contract_iff G mem (f.src.disjoint v) (f.schedule ord),
    ord.prune]
  constructor
  · rintro ⟨bal,nz⟩
    exact ⟨fun H m => bal _ ((ord.2.2 _).mpr ⟨H,m,rfl⟩),nz⟩
  · rintro ⟨bal,nz⟩
    have b : ∀ g ∈ l, g.Balanced L.row L.col := by
      intro g m
      obtain ⟨H,hH,rfl⟩ := (ord.2.2 g).mp m
      exact bal H hH
    exact ⟨b,nz⟩

/-- The input and the choice of remaining rows are unrestricted apart
from the two volume tests. A missing row bijection rejects the proposal. -/
theorem Source.compressed (src : Source h t j ps)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a)
    (dist : distance s v = a*(2*j+1)) :
    let qs := survivors (setup s Z N) t j ps
    PivotOK h v W ↔ ∃ e : ↥(removed s v Z W) ≃ Fresh s v,
      Passes s Z t j ps v (place src.injective (Dictionary.view e (side qs))) := by
  intro qs
  rw [pivot_iff h,and_iff_right sub]
  have test (e : ↥(removed s v Z W) ≃ Fresh s v) :
      Completed A v W ↔
        Passes s Z t j ps v (place src.injective (Dictionary.view e (side qs))) := by
    have dim := (dimensions h sub).mp (Fintype.card_congr e)
    have cnt : v.card = s.card + a := by
      rw [card_sdiff_of_subset sub] at size
      have := card_le_card sub
      have := h.2
      omega
    exact (src.materialize ⟨cnt,dist⟩ sub size e).passes
  constructor
  · intro ok
    let e := Fintype.equivOfCardEq ((dimensions (t := v) h sub).mpr ok.2)
    exact ⟨e,(test e).mp ok⟩
  · rintro ⟨e,pass⟩
    exact (test e).mpr pass

end UMP.HI.PhaseLink.Reduced
