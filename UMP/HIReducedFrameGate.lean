import UMP.HIReducedFrame

/-! # Admission at the original endpoints of the reduced matrix

Both the direction and the allowed height are independent of the released
singleton rows and of any reindexing chosen for the minor.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

/-- The only pairs tested for a crossing tip are the surviving dummies. -/
def gate (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) (H : Finset (Node n r N)) : Gate (Node n r N) :=
  let c := setup s Z N
  ⟨H,decide (Chart.excess c.base (region s Z t j v) H = 1),
    fun z => decide (t.labeled z = true ∧ ∃ p ∈ keptPairs s Z t j, p.1 ∈ H ∧ p.2 ∉ H ∧
      c.height t z = c.height t p.1 + (interior H ((touched s v).image realPair)).card)⟩

def tightTable (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  let c := setup s Z N
  (c.frozen t j).positivePart.keepTight (reduced c t j ps)

theorem Frame.tight_det (f : Frame h t j ps v W a L B) :
    (L.minor (tightTable s Z t j ps)).det = (L.minor (reduced (setup s Z N) t j ps)).det :=
  f.adm.det_keepTight f.src.feasible f.cover f.roots f.length

theorem Frame.excess (f : Frame h t j ps v W a L B)
    {H} (m : H ∈ ((setup s Z N).frozen t j).positivePart.cuts) :
    Chart.excess (setup s Z N).base (region s Z t j v) H =
      Chart.excess (setup s Z N).base L.vertices H := by
  rw [f.vertex]
  apply sum_subset subset_union_left
  intro z hz no
  have sing := (mem_union.mp hz).resolve_left no
  rw [← f.singles] at sing
  have out := f.labels.outside H (mem_filter.mp m).1 z sing
  simp [Frozen.hit,out]

theorem Frame.allowed (f : Frame h t j ps v W a L B)
    {H} (m : H ∈ ((setup s Z N).frozen t j).positivePart.cuts) :
    let c := setup s Z N
    ∃ p ∈ keptPairs s Z t j, p.1 ∈ H ∧ p.2 ∉ H ∧
      ∀ z, (gate s Z t j v H).eligible z = true ↔
        t.labeled z = true ∧ c.height t z = c.height t p.1 + (interior H B.real).card := by
  intro c
  obtain ⟨old,pos⟩ := mem_filter.mp m
  have tip := f.labels.tip H old pos
  rw [f.stored] at tip
  obtain ⟨p,hp,hl,hr,more⟩ := tip
  refine ⟨p,hp,hl,hr,fun z => ?_⟩
  simp only [gate,decide_eq_true_eq,f.real,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨q,hq,ql,qr,eq⟩
    have e : q = p := by_contra fun ne => qr ((more q hq ne).mp ql)
    exact e ▸ eq
  · exact fun eq => ⟨p,hp,hl,hr,eq⟩

theorem Frame.valid (f : Frame h t j ps v W a L B)
    (H) (m : H ∈ ((setup s Z N).frozen t j).positivePart.cuts) :
    (gate s Z t j v H).Valid L.row L.col (L.minor (tightTable s Z t j ps)) := by
  let c := setup s Z N
  obtain ⟨p,hp,hl,hr,good⟩ := f.allowed m
  rw [← f.stored] at hp
  have px : Cross H p := fun h => hr (h.mp hl)
  apply oriented_cut f.rows f.cols
  intro σ nz
  have orig : ∀ e ∈ L.edges σ, reduced c t j ps e.1 e.2 ≠ 0 := by
    intro e he
    have q := nz e he
    unfold tightTable Chart.keepTight at q
    split at q
    · exact q
    · exact (q rfl).elim
  have hm := L.matches_vertices σ
  have mat : Matches B.vertices (L.edges σ) := f.cover ▸ hm
  have tight := (f.adm.bound_and_equality mat f.roots
    (fun e he => f.src.feasible _ _ (orig e he))).2.mp f.length
  refine ⟨tight.unique_crossing m,?_⟩
  intro e he hx
  change Cross H e at hx
  change (gate s Z t j v H).eligible (exposed H e) = true ∧
    Chart.excess c.base (region s Z t j v) H = (if c.base (exposed H e) then 1 else -1)
  have bi (q) (hq : q ∈ L.edges σ) : c.base q.1 = true ∧ c.base q.2 = false :=
    f.src.bi _ _ (orig q hq)
  have side := tight.excess_eq hm bi m he hx
  have lev := f.adm.exposure mat tight f.src.lam m he hx hp px
  have lab := f.src.covered H m _ (exposed_mem hx)
  have lp := f.src.covered H m _ hl
  refine ⟨(good _).mpr ⟨lab,?_⟩,?_⟩
  case refine_2 =>
    rw [f.excess m,side]
    by_cases a : e.1 ∈ H <;> by_cases b : e.2 ∈ H <;>
      simp [exposed,Frozen.hit,Cross,a,b,(bi _ he).1,(bi _ he).2] at hx ⊢
  rw [show exposed H p = p.1 from ite_eq_left hl] at lev
  change Model.Status.price j (c.status t (exposed H e)) =
    Model.Status.price j (c.status t p.1) + ↑(interior H B.real).card at lev
  simp only [status,lab,lp,↓reduceIte,Model.Status.price] at lev
  dsimp only [c] at lev
  omega

end UMP.HI.PhaseLink.Reduced
