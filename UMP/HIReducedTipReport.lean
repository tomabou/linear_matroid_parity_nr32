import UMP.HIReducedTipDormant
import UMP.ShellBorderReport

/-! # Projection on actual slots and nonzero calibration on successful tests -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 512
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border

variable {F : Type} [Field F] {n r N j a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}
    {l : List (Gate (Node n r N))} {i : ↥(maxima s Z t j)}

theorem Frame.report_test (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps) (ord : Ordered s Z t j v l) :
    Completed A v W ↔
      (Cuts.test (outerGate s Z t j v) L.row L.col l (L.minor (tightTable s Z t j ps))
        (visible s Z t j)).det ≠ 0 := by
  rw [← f.test,← f.tight_det]
  exact Cuts.report_iff (c.src.disjoint v) ord.cover (c.isolated v L)
    (fun q => (ord.2.2 _).mpr ⟨q.val,(mem_filter.mp q.property).1,rfl⟩) (f.schedule ord)

def Reported (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n)
    (l : List (Gate (Node n r N))) {I : Type} [Fintype I] [DecidableEq I]
    (L : Frozen.Selection (Node n r N) I) : Prop :=
  (Cuts.test (outerGate s Z t j v) L.row L.col l
    (L.minor (tightTable s Z t j ps)) (visible s Z t j)).det ≠ 0

theorem Contacts.report_tests (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1)) :
    let qs := survivors (setup s Z N) t j ps
    PivotOK h v W ↔ ∃ e : ↥(removed s v Z W) ≃ Fresh s v,
      let L := place c.src.injective (Dictionary.view e (side qs))
      Reported s Z t j ps v l L := by
  intro qs
  rw [pivot_iff h,and_iff_right sub]
  have test (e : ↥(removed s v Z W) ≃ Fresh s v) :
      let L := place c.src.injective (Dictionary.view e (side qs))
      Completed A v W ↔ Reported s Z t j ps v l L := by
    have dim := (dimensions h sub).mp (Fintype.card_congr e)
    have cnt : v.card = s.card + a := by
      rw [card_sdiff_of_subset sub] at size
      have := card_le_card sub
      have := h.2
      omega
    exact (c.src.materialize ⟨cnt,dist⟩ sub size e).report_test c ord
  constructor
  · intro ok
    let e := Fintype.equivOfCardEq ((dimensions (t := v) h sub).mpr ok.2)
    exact ⟨e,(test e).mp ok⟩
  · rintro ⟨e,pass⟩
    exact (test e).mpr pass

/-- The visible output in original slots for a maximal cut, even if
the local dimensions are impossible. -/
noncomputable def exposure (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n)
    (l : List (Gate (Node n r N))) {I : Type} [Fintype I] [DecidableEq I]
    (L : Frozen.Selection (Node n r N) I) (i : ↥(maxima s Z t j)) :=
  Cuts.column (outerGate s Z t j v) L.row L.col l
    (L.minor (tightTable s Z t j ps)) (visible s Z t j) i

theorem Frame.dormant_report (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (sleep : DormantCut s v i.val) (ok : Completed A v W)
    (x : I ⊕ I) (nz : exposure s Z t j ps v l L i x ≠ 0) :
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ i.val ∧ e.2 ∉ i.val ∧
      e.1 = Sum.elim L.row L.col x := by
  have pass := (f.report_test c ord).mp ok
  have all : ∀ g ∈ l, g.Balanced L.row L.col :=
    fun _ m => by_contra fun bad => pass (Cuts.test_bad ord.cover m bad)
  have bal : ∀ p, (outerGate s Z t j v p).Balanced L.row L.col :=
    fun p => all _ ((ord.2.2 _).mpr ⟨p.val,(mem_filter.mp p.property).1,rfl⟩)
  rw [exposure,Cuts.column_ok (c.src.disjoint v) ord.cover bal all,ord.prune] at nz
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero nz
  split at hk
  · rename_i eq
    subst x
    exact f.dormant_tip c bal sleep l hk
  · contradiction

theorem Frame.dormant_axis (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (sleep : DormantCut s v i.val) (ok : Completed A v W) :
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ i.val ∧ e.2 ∉ i.val ∧
      ∃ x : I ⊕ I, e.1 = Sum.elim L.row L.col x ∧ ∃ u : Fˣ,
        exposure s Z t j ps v l L i = (u : F) • (Pi.single x 1 : I ⊕ I → F) := by
  have ne : ∃ x, exposure s Z t j ps v l L i x ≠ 0 := by
    by_contra! zero
    apply (f.report_test c ord).mp ok
    apply Matrix.det_eq_zero_of_column_eq_zero (.inl i)
    intro y
    unfold exposure at zero
    simp [Cuts.test,Matrix.mul_apply,Cuts.report,zero]
  obtain ⟨x,nz⟩ := ne
  obtain ⟨e,m,inside,out,eq⟩ := f.dormant_report c ord sleep ok x nz
  refine ⟨e,m,inside,out,x,eq,Units.mk0 _ nz,?_⟩
  ext y
  by_cases same : y = x
  · simp [same]
  have zero : exposure s Z t j ps v l L i y = 0 := by
    by_contra n
    obtain ⟨q,mq,hq,oq,eq'⟩ := f.dormant_report c ord sleep ok y n
    have pair := (c.reduced_external_buds.unique_split (mem_filter.mp i.property).1).unique
      (show q ∈ keptPairs s Z t j ∧ Cross i.val q from ⟨mq,fun cr => oq (cr.mp hq)⟩)
      (show e ∈ keptPairs s Z t j ∧ Cross i.val e from ⟨m,fun cr => out (cr.mp inside)⟩)
    subst q
    have name := eq'.symm.trans eq
    apply same
    rcases y with y|y <;> rcases x with x|x
    · exact congrArg Sum.inl (L.row_injective name)
    · exact (L.disjoint _ _ name).elim
    · exact (L.disjoint _ _ name.symm).elim
    · exact congrArg Sum.inr (L.col_injective name)
  simp [same,zero]


/-- All shells can be calibrated together on the actual empty exchange.
The round j of the hit need not be zero. -/
theorem Contacts.empty_axis (c : Contacts h t j ps) (ord : Ordered s Z t j s l) :
    let qs := survivors (setup s Z N) t j ps
    ∃ d : ↥(removed s s Z Z) ≃ Fresh s s,
      let L := place c.src.injective (Dictionary.view d (side qs))
      ∀ i : ↥(maxima s Z t j), ∃ e ∈ keptPairs s Z t j, e.1 ∈ i.val ∧ e.2 ∉ i.val ∧
        ∃ x, e.1 = Sum.elim L.row L.col x ∧ ∃ u : Fˣ,
          exposure s Z t j ps s l L i = (u : F) • Pi.single x 1 := by
  intro qs
  let d := Fintype.equivOfCardEq ((dimensions (t := s) h (Subset.refl Z)).mpr h.2)
  have sh : Shape s s j 0 := ⟨rfl,by simp [distance]⟩
  have f := c.src.materialize sh (Subset.refl Z) (by simp) d
  refine ⟨d,?_⟩
  intro L i
  exact f.dormant_axis c ord (i := i) (by simp [DormantCut,touched]) h

end UMP.HI.PhaseLink.Reduced
