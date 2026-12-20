import UMP.HIReducedColumnNames

/-! # Transfer every square proposal to an uncompleted local support

Agreement of the two supports is required only on real pairs touching
the chosen wall. This includes all deeper cuts, not just the outer gate.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff
set_option synthInstance.maxSize 1024

variable {F : Type} [Field F] {n r N j a : ℕ} {s v P : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Frozen.Support (Node n r N)}
    {l : List (Gate (Node n r N))} {H K : Finset (Node n r N)}

theorem touch_toggle (s P : UMP.Selection n) : touched s (s ∆ P) = P := by
  change s ∆ (s ∆ P) = P
  rw [symmDiff_symmDiff_cancel_left]

omit [Field F] in
theorem restrict_region (s v : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) (z) (hz : z ∈ H) :
    z ∈ region s Z t j v ↔
      z ∈ region s Z t j (s ∆ localSupport (touched s v) H) := by
  rw [region,region,mem_band,mem_band,touch_toggle]
  apply or_congr_left
  constructor
  · rintro ⟨e,m,d,rfl⟩
    exact ⟨e,mem_filter.mpr ⟨m,d,hz⟩,d,rfl⟩
  · rintro ⟨e,m,d,rfl⟩
    exact ⟨e,(mem_filter.mp m).1,d,rfl⟩

theorem restrict_interior (Q : UMP.Selection n) (sub : K ⊆ H) :
    Frozen.interior K (Q.image realPair) =
      Frozen.interior K ((localSupport Q H).image realPair) := by
  ext p
  rw [Frozen.interior,Frozen.interior,mem_filter,mem_filter]
  constructor
  · rintro ⟨m,b⟩
    obtain ⟨e,hq,rfl⟩ := mem_image.mp m
    exact ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨hq,false,sub b.1⟩,rfl⟩,b⟩
  · rintro ⟨m,b⟩
    exact ⟨image_mono realPair (filter_subset _ _) m,b⟩

theorem restrict_excess {V : Type} [DecidableEq V] (base : V → Bool)
    (U K : Finset V) :
    Frozen.Chart.excess base U K = Frozen.Chart.excess base (U ∩ K) K := by
  symm
  apply sum_subset inter_subset_left
  intro z h m
  have no : z ∉ K := fun k => m (mem_inter.mpr ⟨h,k⟩)
  simp [Frozen.hit,no]

omit [Field F] in
theorem restrict_gate (s v : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (sub : K ⊆ H) :
    gate s Z t j v K = gate s Z t j (s ∆ localSupport (touched s v) H) K := by
  let w := s ∆ localSupport (touched s v) H
  have e : region s Z t j v ∩ K = region s Z t j w ∩ K := by
    ext z
    simp only [mem_inter]
    exact and_congr_left fun hz => restrict_region _ _ _ _ _ _ _ (sub hz)
  have same : Frozen.Chart.excess (setup s Z N).base (region s Z t j v) K =
      Frozen.Chart.excess (setup s Z N).base (region s Z t j w) K := by
    rw [restrict_excess,e,← restrict_excess]
  unfold gate
  simp only [same,touch_toggle,restrict_interior (touched s v) sub]
  rfl

omit [Field F] in
theorem Ordered.eq_order (ord : Ordered s Z t j v l) : l = cutOrder s Z t j v := by
  unfold cutOrder
  rw [← ord.1,List.map_map]
  symm
  refine Eq.trans (b := l.map id) ?_ (by simp)
  exact List.map_congr_left fun g m => by
    obtain ⟨K,_,rfl⟩ := (ord.2.2 g).mp m
    rfl

omit [Field F] in
theorem Ordered.below_local (ord : Ordered s Z t j v l) (H : Finset (Node n r N)) :
    let w := s ∆ localSupport (touched s v) H
    Cuts.below (gate s Z t j v H) l =
      Cuts.below (gate s Z t j w H) (cutOrder s Z t j w) := by
  intro w
  rw [ord.eq_order,Cuts.below,Cuts.below,cutOrder,cutOrder,List.filter_map,List.filter_map]
  change List.map (gate s Z t j v) ((Gate.postorder (cuts s Z t j)).filter
    fun K => decide (K ⊆ H)) =
      List.map (gate s Z t j w) ((Gate.postorder (cuts s Z t j)).filter
        fun K => decide (K ⊆ H))
  apply List.map_congr_left
  intro K m
  exact restrict_gate _ _ _ _ _ (of_decide_eq_true (List.mem_filter.mp m).2)

theorem Frame.placed_local (f : Frame h t j ps v W a L B) (m : H ∈ cuts s Z t j) :
    Named.Placed L (region s Z t j (s ∆ localSupport (touched s v) H)) H (setup s Z N).base := by
  refine ⟨f.rows,f.cols,fun z hz => ?_⟩
  rw [← restrict_region _ _ _ _ _ _ _ hz,f.vertex,mem_union,← f.singles]
  exact or_iff_left (fun single => f.adm.outside _ m z single hz)

theorem Frame.column_local (f : Frame h t j ps v W a L B)
    (ord : Ordered s Z t j v l) (i : ↥(maxima s Z t j)) :
    ∃ u : Fˣ, (fun y => ∑ x, if y = Sum.map L.row L.col x then
      exposure s Z t j ps v l L i x else 0) =
      (u : F) • localColumn s Z t j ps i.val (localSupport (touched s v) i.val) := by
  have placed := f.placed_local (mem_filter.mp i.property).1
  obtain ⟨u,eq⟩ := Named.Placed.column (G := outerGate s Z t j v) (i := i) placed
    l (tightTable s Z t j ps) (visible s Z t j)
  refine ⟨u,?_⟩
  unfold exposure
  rw [eq]
  unfold outerGate
  rw [ord.below_local,restrict_gate s v Z t j (Subset.refl i.val)]
  rfl

theorem Frame.column_Q (f : Frame h t j ps (s ∆ P) W a L B)
    (ord : Ordered s Z t j (s ∆ P) l) (i : ↥(maxima s Z t j)) :
    ∃ u : Fˣ, (fun y => ∑ x, if y = Sum.map L.row L.col x then
      exposure s Z t j ps (s ∆ P) l L i x else 0) =
      (u : F) • localColumn s Z t j ps i.val (localSupport P i.val) := by
  simpa only [touch_toggle] using f.column_local ord i

end UMP.HI.PhaseLink.Reduced

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff
set_option synthInstance.maxSize 1024

variable {F : Type} [Field F] {n r N j a : ℕ} {s v P : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Frozen.Support (Node n r N)}
    {l : List (Gate (Node n r N))} {H K : Finset (Node n r N)}

theorem Frame.map_tag (f : Frame h t j ps v W a L B) (x : I ⊕ I)
    (z) (eq : z = Sum.elim L.row L.col x) :
    Sum.map L.row L.col x = Named.tag ((setup s Z N).base z) z := by
  subst z
  cases x <;> simp [Named.tag,f.rows,f.cols]

theorem scatter_axis {E : Type} [DecidableEq E] (g : I → E) (x : I) (u : F) :
    (fun y => ∑ i, if y = g i then (u • (Pi.single x 1 : I → F)) i else 0) =
      u • (Pi.single (g x) 1 : E → F) := by
  classical
  funext y
  rw [sum_eq_single x]
  · simp [Pi.single_apply]
  · intro i _ ne
    simp [ne]
  · simp

theorem Contacts.local_empty (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) :
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ i.val ∧ e.2 ∉ i.val ∧
      ∃ u : Fˣ, localColumn s Z t j ps i.val ∅ =
        (u : F) • Pi.single (Named.tag ((setup s Z N).base e.1) e.1) 1 := by
  let ord := c.src.ordered s
  obtain ⟨d,b⟩ := c.empty_axis ord
  obtain ⟨e,m,he,ho,x,hx,u,eq⟩ := b i
  have sh : Shape s s j 0 := ⟨rfl,by simp [distance]⟩
  have f := c.src.materialize sh (Subset.refl Z) (by simp) d
  obtain ⟨w,hw⟩ := f.column_local ord i
  have empty : localSupport (touched s s) i.val = ∅ := by simp [localSupport,touched]
  rw [empty,eq,scatter_axis,f.map_tag x _ hx] at hw
  refine ⟨e,m,he,ho,w⁻¹*u,?_⟩
  rw [Units.val_mul,← smul_smul,hw,smul_smul,Units.inv_mul,one_smul]

end UMP.HI.PhaseLink.Reduced
