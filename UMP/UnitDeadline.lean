import UMP.UnitAtlasKids

/-!
# Two page reads for a tightness query

At round i the endpoints have a common owner exactly when the first
common positive cut has tick at most i. Append an implicit common
root at j. A proposed sum of prices determines the only possible tick,
so only that page and the preceding one need inspection.
-/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}
variable {y : Node n r N} {i : ℕ}

def meet {V : Type} [DecidableEq V] (b : Atlas V) (x y : V) (i : ℕ) :=
  if b.rows.size ≤ i then true
  else
    let page := b.row i
    (page.owner x).isSome && decide (page.owner x = page.owner y)

def atPrice {V : Type} [DecidableEq V] (b : Atlas V) (x y : V) (z : ℤ) :=
  let i := z.toNat/2
  decide (z = 2*(i:ℤ)+1) && b.meet x y i && (i == 0 || decide (¬ b.meet x y (i-1) = true))

namespace Valid
variable (v : Sound a t j)
include v

theorem joint (lt : i < j) :
    a.meet x y i = true ↔ ∃ H, Active t i H ∧ x ∈ H ∧ y ∈ H := by
  have u := lt.trans_eq v.size.symm
  have w := v.row i u
  rw [meet,ite_eq_right (not_le.mpr u),Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨b,e⟩,eq⟩
    obtain ⟨m,l⟩ := (w.owner _ _).mp e
    exact ⟨_,(w.source _ m).1,l,((w.owner _ _).mp (eq.symm.trans e)).2⟩
  · rintro ⟨H,m,l,r⟩
    obtain ⟨b,d,rfl⟩ := w.covers _ m
    have e := (w.owner b x).mpr ⟨d,l⟩
    exact ⟨⟨_,e⟩,e.trans ((w.owner b y).mpr ⟨d,r⟩).symm⟩

theorem earlier (m : H ∈ t.cuts) (l : x ∈ H) (r : y ∈ H) (e : t.tick H ≤ i) :
    a.meet x y i = true := by
  by_cases lt : i < j
  · let S := t.cuts.filter fun K => H ⊆ K ∧ t.tick K ≤ i
    have ne : S.Nonempty := ⟨H,mem_filter.mpr ⟨m,Subset.rfl,e⟩⟩
    obtain ⟨K,u,large⟩ := S.exists_max_image card ne
    obtain ⟨k,sub,w⟩ := mem_filter.mp u
    refine (v.joint lt).mpr ⟨K,⟨k,w,?_⟩,sub l,sub r⟩
    intro R mem above
    by_contra! no
    exact (not_le.mpr (card_lt_card above))
      (large _ (mem_filter.mpr ⟨mem,sub.trans above.1,no⟩))
  · rw [meet,ite_eq_left (by rw [v.size];omega)]

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem clock (c : Contacts h t j ps)
    (times : ∀ H ∈ cuts s Z t j,
      ((setup s Z N).frozen t j).positivePart.nodeTime H = 2*(t.tick H : ℤ)+1)
    (x y : Node n r N) :
    ∃ d : ℕ, ((setup s Z N).frozen t j).positivePart.deadline x y = 2*(d:ℤ)+1 ∧
      ∀ i, a.meet x y i = true ↔ d ≤ i := by
  rcases c.src.lam.root_or_lca x y with top|⟨H,k⟩
  · refine ⟨j,Chart.root_deadline top,fun i => ?_⟩
    by_cases lt : i < j
    · rw [v.joint lt]
      refine ⟨?_,fun p => (not_le.mpr lt p).elim⟩
      rintro ⟨K,d,w⟩
      exact (top _ (in_cuts_at lt d) w).elim
    · simp [meet,v.size,le_of_not_gt lt]
  · refine ⟨t.tick H,k.time.trans (times H k.1),fun i => ⟨fun w => ?_,v.earlier
      (mem_filter.mp k.1).1 k.2.1 k.2.2.1⟩⟩
    by_cases lt : i < j
    · obtain ⟨K,d,e,f⟩ := (v.joint lt).mp w
      have mq : K ∈ cuts s Z t j := in_cuts_at lt d
      exact ((monotone c k.1 mq k.2.1 e).mp (k.2.2.2 K mq e f)).trans d.2.1
    · exact (cut_tick_lt (s := s) (Z := Z) (t := t) (j := j) k.1).le.trans (le_of_not_gt lt)

theorem tight (c : Contacts h t j ps)
    (times : ∀ H ∈ cuts s Z t j,
      ((setup s Z N).frozen t j).positivePart.nodeTime H = 2*(t.tick H : ℤ)+1)
    (x y : Node n r N) (z : ℤ) :
    a.atPrice x y z = true ↔ z = ((setup s Z N).frozen t j).positivePart.deadline x y := by
  obtain ⟨d,eq,w⟩ := v.clock c times x y
  simp only [atPrice,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    w,eq]
  omega

end Valid
end UMP.UnitSearch.Atlas
