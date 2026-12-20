import UMP.ShellBandSparseHI
import UMP.ShellArea

/-! # Nested wall volumes in a logged HI phase

Every positive cut has a registration round strictly below the stop
round. The rounds of all the walls containing a fixed real pair are
distinct, even when several walls split the same auxiliary pair.
-/

namespace UMP.Frozen.Chart
open Finset
variable {V : Type*} [DecidableEq V] {D : Chart V} {H K : Finset V}

theorem nodeTime_lt_d (pos : ∀ C ∈ D.cuts, 0 < D.weight C) (m : H ∈ D.cuts) :
    D.nodeTime H < D.d := by
  have mass : 0 < ∑ C ∈ D.cuts, if H ⊆ C then D.weight C else 0 := by
    refine sum_pos' (fun C mc => ?_) ⟨H,m,?_⟩
    · split
      · exact (pos C mc).le
      · exact le_rfl
    · simpa using pos H m
  unfold nodeTime
  omega

theorem nodeTime_strict (pos : ∀ C ∈ D.cuts, 0 < D.weight C) (m : H ∈ D.cuts)
    (sub : H ⊂ K) : D.nodeTime H < D.nodeTime K := by
  have mass : (∑ C ∈ D.cuts, if K ⊆ C then D.weight C else 0) <
      ∑ C ∈ D.cuts, if H ⊆ C then D.weight C else 0 := by
    refine sum_lt_sum ?_ ⟨H,m,?_⟩
    · intro C mc
      by_cases a : K ⊆ C
      · rw [ite_eq_left a,ite_eq_left (sub.1.trans a)]
      · rw [ite_eq_right a]
        split
        · exact (pos C mc).le
        · exact le_rfl
    · simpa [sub.2] using pos H m
  unfold nodeTime
  omega

end UMP.Frozen.Chart

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {H C : Finset (Node n r N)}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)

include h good bound hit

theorem logged_tick_lt (m : C ∈ cuts s Z t j) : t.tick C < j := by
  let D := ((setup s Z N).frozen t j).positivePart
  have positive : ∀ W ∈ D.cuts, 0 < D.weight W := fun W mw => (mem_filter.mp mw).2
  have gap : D.nodeTime C < 2*(j:ℤ)+1 := Frozen.Chart.nodeTime_lt_d positive m
  rw [logged_nodeTime h good bound hit m] at gap
  omega

theorem logged_tick_strict (m : C ∈ cuts s Z t j) (mh : H ∈ cuts s Z t j)
    (sub : C ⊂ H) : t.tick C < t.tick H := by
  let D := ((setup s Z N).frozen t j).positivePart
  have positive : ∀ W ∈ D.cuts, 0 < D.weight W := fun W mw => (mem_filter.mp mw).2
  have gap := Frozen.Chart.nodeTime_strict positive m sub
  rw [logged_nodeTime h good bound hit m,logged_nodeTime h good bound hit mh] at gap
  omega

/-- Any nonnegative charge per tick, for either side of the basis or both. -/
theorem logged_weighted_volume (U : UMP.Selection n) (w : ℕ → ℕ) :
    ∑ H ∈ cuts s Z t j, (localSupport U H).card * w (t.tick H) ≤
      U.card * ∑ b ∈ range j, w b := by
  have src := (scheduleLog_contacts h good bound hit).src
  calc
    _ = ∑ C ∈ cuts s Z t j, ∑ i ∈ U, if (Sum.inl (i,false) : Node n r N) ∈ C
        then w (t.tick C) else 0 := by
      apply sum_congr rfl
      intro C m
      rw [← sum_filter,sum_const,smul_eq_mul,localSupport]
      congr 2
      apply filter_congr
      exact fun i _ => ⟨fun ⟨b,hb⟩ => (src.real_complete m i b).mp hb,
        fun hi => ⟨false,hi⟩⟩
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (g := fun _ => ∑ b ∈ range j, w b) ?_).trans_eq
        (sum_const_nat fun _ _ => rfl)
      intro i _
      let S := (cuts s Z t j).filter fun C => (Sum.inl (i,false) : Node n r N) ∈ C
      have inj : Set.InjOn t.tick S := by
        intro C m H mh eq
        obtain ⟨mc,u⟩ := mem_filter.mp m
        obtain ⟨mw,v⟩ := mem_filter.mp mh
        by_contra ne
        rcases src.lam C mc H mw _ u v with sub|sub
        · exact (logged_tick_strict h good bound hit mc mw
            (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).ne eq
        · exact (logged_tick_strict h good bound hit mw mc
            (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)).ne eq.symm
      have sub : S.image t.tick ⊆ range j := by
        intro b m
        obtain ⟨C,hc,rfl⟩ := mem_image.mp m
        exact mem_range.mpr (logged_tick_lt h good bound hit (mem_filter.mp hc).1)
      rw [← sum_filter,← sum_image inj]
      exact sum_le_sum_of_subset sub

theorem logged_volume (U : UMP.Selection n) :
    ∑ H ∈ cuts s Z t j, (localSupport U H).card ≤ U.card * j := by
  simpa using logged_weighted_volume h good bound hit U (fun _ => 1)

/-- The sum of the local deadlines over occurrences of a given real
ID is at most the sum of the first j odd numbers. -/
theorem logged_square_volume :
    ∑ H ∈ cuts s Z t j, (localSupport univ H).card * (2*t.tick H+1) ≤ n * j^2 := by
  have sq (m : ℕ) : (∑ b ∈ range m, (2*b+1)) = m^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih]
      ring
  simpa [sq] using logged_weighted_volume h good bound hit univ (fun b => 2*b+1)

theorem logged_total_volume :
    ∑ H ∈ cuts s Z t j, (localSupport univ H).card ≤ n * j := by
  simpa using logged_volume h good bound hit univ

end UMP.HI.PhaseLink.Reduced

namespace UMP.HI.PhaseLink.Reduced
open Finset Dictionary Config Cover Augment Peel Reverse

variable {n r N j : ℕ}

/-- Each output consists of one earlier unit and the incoming unit,
in basis order. No Cartesian product within a unit occurs. -/
def across (s X Y : UMP.Selection n) :=
  ((X ∩ s) ×ˢ (Y \ s)) ∪ ((Y ∩ s) ×ˢ (X \ s))

def crossScan (s : UMP.Selection n) : UMP.Selection n → List (UMP.Selection n) →
    List (Finset (Fin n × Fin n))
  | _, [] => []
  | X, Y :: rest => across s X Y :: crossScan s (X ∪ Y) rest

def Apart (s : UMP.Selection n) (allowed : Finset (Fin n × Fin n))
    (X Y : UMP.Selection n) : Prop := Disjoint X Y ∧ across s X Y ⊆ allowed

theorem Apart.append {s X Y Z : UMP.Selection n} {allowed : Finset (Fin n × Fin n)}
    (x : Apart s allowed X Z) (y : Apart s allowed Y Z) :
    Apart s allowed (X ∪ Y) Z := by
  refine ⟨disjoint_union_left.mpr ⟨x.1,y.1⟩,?_⟩
  intro e m
  have alt : e ∈ across s X Z ∨ e ∈ across s Y Z := by
    simp only [across,mem_union,mem_product,mem_inter,mem_sdiff] at m ⊢
    tauto
  exact alt.elim (fun u => x.2 u) (fun u => y.2 u)

/-- The potential excludes cells with both indices already processed. -/
theorem crossScan_bound {s X : UMP.Selection n} {allowed : Finset (Fin n × Fin n)}
    {us : List (UMP.Selection n)} (a : (X :: us).Pairwise (Apart s allowed)) :
    ((crossScan s X us).map card).sum ≤ (allowed \ (X ×ˢ X)).card := by
  induction us generalizing X with
  | nil => simp [crossScan]
  | cons Y us ih =>
    obtain ⟨px,rest⟩ := List.pairwise_cons.mp a
    obtain ⟨py,tail⟩ := List.pairwise_cons.mp rest
    have d := px Y List.mem_cons_self
    have next := ih (X := X ∪ Y) (List.pairwise_cons.mpr
      ⟨fun Z hz => (px _ (List.mem_cons_of_mem _ hz)).append (py _ hz),tail⟩)
    let T := (X ∪ Y) ×ˢ (X ∪ Y)
    have sub : across s X Y ⊆ T := by
      intro e m
      simp only [across,T,mem_union,mem_product,mem_inter,mem_sdiff] at m ⊢
      tauto
    have miss : Disjoint (across s X Y) (allowed \ T) :=
      disjoint_left.mpr fun _ m g => (mem_sdiff.mp g).2 (sub m)
    have inc : across s X Y ∪ (allowed \ T) ⊆ allowed \ (X ×ˢ X) := by
      intro e m
      rcases mem_union.mp m with q|q
      · refine mem_sdiff.mpr ⟨d.2 q,fun m => ?_⟩
        obtain ⟨l,r⟩ := mem_product.mp m
        rcases mem_union.mp q with h|h
        · exact disjoint_left.mp d.1 r (mem_sdiff.mp (mem_product.mp h).2).1
        · exact disjoint_left.mp d.1 l (mem_inter.mp (mem_product.mp h).1).1
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp q).1,fun m => (mem_sdiff.mp q).2
          (product_subset_product subset_union_left subset_union_left m)⟩
    have size := card_le_card inc
    rw [card_union_of_disjoint miss] at size
    exact (Nat.add_le_add_left next _).trans size

variable {F : Type} [Field F] {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {H : Finset (Node n r N)}

/-- Mathematical charges. This set need never be materialized by a scan. -/
noncomputable def wallCells (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) := by
  classical
  let D := ((setup s Z N).frozen t j).positivePart
  exact (s ×ˢ (univ \ s)).filter fun e => D.LCA (.inl (e.1,false)) (.inl (e.2,false)) H

omit [Field F] in
theorem wallCells_bound (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) :
    ∑ H ∈ cuts s Z t j, (wallCells s Z t j H).card ≤ s.card * (n - s.card) := by
  classical
  have cnt : (s ×ˢ (univ \ s)).card = s.card * (n - s.card) := by
    rw [card_product,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]
  rw [← cnt]
  apply Shell.disjoint_entries _ _ _ (fun _ _ => filter_subset _ _)
  intro C mc K mk e left right
  have a := (mem_filter.mp left).2
  have b := (mem_filter.mp right).2
  exact Subset.antisymm (a.2.2.2 K mk b.2.1 b.2.2.1) (b.2.2.2 C mc a.2.1 a.2.2.1)

/-- Every immediate child contributes its own group. Records of a
direct real pair are a separate singleton group. The signature uses
all proper descendants as a proof device, not as a lookup procedure. -/
def subwalls (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) (i : Fin n) :=
  (cuts s Z t j).filter fun C => C ⊂ H ∧ Sum.inl (i,false) ∈ C

/-- Equal nonempty signatures of containing walls are not required.
Two IDs are in the same group if some proper positive subwall contains
both. Thus siblings nested further below a child remain in one group. -/
def unitAt (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) (i : Fin n) :=
  (localSupport univ H).filter fun l => i = l ∨
    ∃ C ∈ subwalls s Z t j H i, Sum.inl (l,false) ∈ C

def unitsAt (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) :=
  (localSupport univ H).image (unitAt s Z t j H)

variable {ps : List (Frozen.Pivot (Node n r N))} {A : PairMatrix F r n}
    {h : Completed A s Z} {X Y : UMP.Selection n}

omit [Field F] in
/-- The groups cover precisely the real IDs of the wall. -/
theorem unitsAt_cover {i : Fin n} :
    (∃ X ∈ unitsAt s Z t j H, i ∈ X) ↔ i ∈ localSupport univ H := by
  constructor
  · rintro ⟨X,m,w⟩
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp w).1
  · intro mi
    exact ⟨_,mem_image_of_mem _ mi,mem_filter.mpr ⟨mi,.inl rfl⟩⟩

theorem Source.unitAt_unique (src : Source h t j ps) (mx : X ∈ unitsAt s Z t j H)
    {i : Fin n} (mi : i ∈ X) : X = unitAt s Z t j H i := by
  have shares (a b : Fin n) (mb : b ∈ unitAt s Z t j H a) :
      unitAt s Z t j H a ⊆ unitAt s Z t j H b := by
    intro l ml
    obtain ⟨ll,rest⟩ := mem_filter.mp ml
    refine mem_filter.mpr ⟨ll,?_⟩
    rcases (mem_filter.mp mb).2 with rfl|⟨C,mc,inb⟩
    · exact rest
    obtain ⟨c,sub,ina⟩ := mem_filter.mp mc
    right
    rcases rest with rfl|⟨D,md,inside⟩
    · exact ⟨C,mem_filter.mpr ⟨c,sub,inb⟩,ina⟩
    obtain ⟨d,below,also⟩ := mem_filter.mp md
    rcases src.lam _ c _ d _ ina also with cd|dc
    · exact ⟨D,mem_filter.mpr ⟨d,below,cd inb⟩,inside⟩
    · exact ⟨C,mem_filter.mpr ⟨c,sub,inb⟩,dc inside⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp mx
  have sub := shares a i mi
  exact Subset.antisymm sub (shares i a (sub (mem_filter.mpr ⟨ha,.inl rfl⟩)))

theorem Source.unitsAt_apart (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    (mx : X ∈ unitsAt s Z t j H) (my : Y ∈ unitsAt s Z t j H) (ne : X ≠ Y) :
    Apart s (wallCells s Z t j H) X Y := by
  classical
  have physical (U) (mu : U ∈ unitsAt s Z t j H) (a) (ma : a ∈ U) :
      (Sum.inl (a,false) : Node n r N) ∈ H := by
    obtain ⟨b,hb⟩ := (mem_filter.mp
      (show a ∈ localSupport univ H from unitsAt_cover.mp ⟨U,mu,ma⟩)).2
    exact (src.real_complete m a b).mp hb
  have own (U V) (mu : U ∈ unitsAt s Z t j H) (mv : V ∈ unitsAt s Z t j H)
      (diff : U ≠ V) (a b : Fin n) (i : a ∈ U ∩ s) (l : b ∈ V \ s) :
      (a,b) ∈ wallCells s Z t j H := by
    obtain ⟨u,sa⟩ := mem_inter.mp i
    obtain ⟨v,sb⟩ := mem_sdiff.mp l
    have aa := physical _ mu _ u
    have bb := physical _ mv _ v
    refine mem_filter.mpr ⟨mem_product.mpr ⟨sa,mem_sdiff.mpr ⟨mem_univ _,sb⟩⟩,
      m,aa,bb,?_⟩
    intro C mc ac bc
    by_contra no
    have small : C ⊂ H := ⟨(src.lam _ m _ mc _ aa ac).resolve_left no,no⟩
    have inU : b ∈ U := by
      rw [src.unitAt_unique mu u]
      exact mem_filter.mpr ⟨unitsAt_cover.mp ⟨V,mv,v⟩,.inr
        ⟨C,mem_filter.mpr ⟨mc,small,ac⟩,bc⟩⟩
    exact diff ((src.unitAt_unique mu inU).trans (src.unitAt_unique mv v).symm)
  refine ⟨disjoint_left.mpr fun _ u v => ne
    ((src.unitAt_unique mx u).trans (src.unitAt_unique my v).symm),?_⟩
  rintro ⟨a,b⟩ hit
  rcases mem_union.mp hit with l|l
  · exact own X Y mx my ne _ _ (mem_product.mp l).1 (mem_product.mp l).2
  · exact own Y X my mx ne.symm _ _ (mem_product.mp l).1 (mem_product.mp l).2

/-- Any order of the units works. The list may even omit some units.
The cost here is the number of opposite-side real ID pairs emitted. -/
theorem Source.crossScan_area (src : Source h t j ps)
    (order : Finset (Node n r N) → List (UMP.Selection n))
    (valid : ∀ H ∈ cuts s Z t j, (order H).Nodup ∧ ∀ U ∈ order H, U ∈ unitsAt s Z t j H) :
    ∑ H ∈ cuts s Z t j, ((crossScan s ∅ (order H)).map card).sum ≤ s.card * (n - s.card) := by
  refine LE.le.trans ?_ (wallCells_bound s Z t j)
  apply sum_le_sum
  intro H m
  obtain ⟨nd,sub⟩ := valid H m
  have ok : (order H).Pairwise (Apart s (wallCells s Z t j H)) :=
    nd.imp_of_mem fun {_ _} u v diff => src.unitsAt_apart m (sub _ u) (sub _ v) diff
  have ok' : ((∅ : UMP.Selection n) :: order H).Pairwise (Apart s (wallCells s Z t j H)) :=
    List.pairwise_cons.mpr ⟨by simp [Apart,across],ok⟩
  exact (crossScan_bound ok').trans (card_le_card sdiff_subset)

/-- The complete partition. Its order and the naming of groups are only
used to state the accounting result, with no fee asserted for finding them. -/
theorem logged_cross_volume [DecidableEq F] {k : ℕ} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    let area := ∑ H ∈ cuts s Z t j,
      ((crossScan s ∅ (unitsAt s Z t j H).toList).map card).sum
    area ≤ s.card * (n - s.card) ∧ 2 * area ≤ n * r := by
  intro area
  have lim : area ≤ s.card * (n - s.card) :=
    (scheduleLog_contacts h good bound hit).src.crossScan_area _
      (fun _ _ => ⟨nodup_toList _,fun _ m => mem_toList.mp m⟩)
  refine ⟨lim,(Nat.mul_le_mul_left 2 lim).trans ?_⟩
  rw [← Nat.mul_assoc,Nat.mul_comm n r]
  exact Nat.mul_le_mul h.independent.bound (Nat.sub_le _ _)

section
variable {a b : Fin n} {us : List (UMP.Selection n)}

omit [Field F] in
/-- One endpoint has already appeared, the other appears later. -/
theorem crossScan_later (left : a ∈ s) (right : b ∉ s) (mx : X ∈ us)
    (seen : a ∈ Y ∧ b ∈ X ∨ b ∈ Y ∧ a ∈ X) :
    ∃ B ∈ crossScan s Y us, (a,b) ∈ B := by
  induction us generalizing Y with
  | nil => simp at mx
  | cons U us ih =>
    rw [crossScan]
    rcases List.mem_cons.mp mx with rfl|later
    · exact ⟨_,List.mem_cons_self,mem_union.mpr
        (seen.imp (fun z => mem_product.mpr
          ⟨mem_inter.mpr ⟨z.1,left⟩,mem_sdiff.mpr ⟨z.2,right⟩⟩)
          (fun z => mem_product.mpr ⟨mem_inter.mpr ⟨z.2,left⟩,mem_sdiff.mpr ⟨z.1,right⟩⟩))⟩
    obtain ⟨B,m,h⟩ := ih (Y := Y ∪ U) later
      (seen.imp (fun z => ⟨mem_union_left _ z.1,z.2⟩) (fun z => ⟨mem_union_left _ z.1,z.2⟩))
    exact ⟨B,List.mem_cons_of_mem _ m,h⟩

omit [Field F] in
theorem crossScan_distinct (left : a ∈ s) (right : b ∉ s)
    (mx : X ∈ us) (my : Y ∈ us) (diff : X ≠ Y) (ax : a ∈ X) (by' : b ∈ Y)
    (seen : UMP.Selection n) : ∃ B ∈ crossScan s seen us, (a,b) ∈ B := by
  induction us generalizing seen with
  | nil => simp at mx
  | cons U us ih =>
    rw [crossScan]
    suffices ∃ B ∈ crossScan s (seen ∪ U) us, (a,b) ∈ B by
      obtain ⟨B,m,h⟩ := this
      exact ⟨B,List.mem_cons_of_mem _ m,h⟩
    rcases List.mem_cons.mp mx with eq|tail
    · subst U
      exact crossScan_later left right ((List.mem_cons.mp my).resolve_left diff.symm)
        (.inl ⟨mem_union_right _ ax,by'⟩)
    rcases List.mem_cons.mp my with eq|more
    · subst U
      exact crossScan_later left right tail (.inr ⟨mem_union_right _ by',ax⟩)
    exact ih tail more _

/-- Every pair charged to its least common positive wall is produced.
In particular, removing the same-child rectangles loses no cross-unit
pair, including when the real endpoints are several levels below H. -/
theorem Source.crossScan_complete (src : Source h t j ps)
    (cell : (a,b) ∈ wallCells s Z t j H)
    (all : ∀ X ∈ unitsAt s Z t j H, X ∈ us) :
    ∃ B ∈ crossScan s ∅ us, (a,b) ∈ B := by
  classical
  obtain ⟨m,lca⟩ := mem_filter.mp cell
  obtain ⟨left,right⟩ := mem_product.mp m
  have x : a ∈ localSupport univ H := mem_filter.mpr ⟨mem_univ _,false,lca.2.1⟩
  have y : b ∈ localSupport univ H := mem_filter.mpr ⟨mem_univ _,false,lca.2.2.1⟩
  obtain ⟨X,mx,ax⟩ := (unitsAt_cover (s := s) (Z := Z) (t := t) (j := j)).mpr x
  obtain ⟨Y,my,by'⟩ := (unitsAt_cover (s := s) (Z := Z) (t := t) (j := j)).mpr y
  refine crossScan_distinct left (mem_sdiff.mp right).2 (all X mx) (all Y my) ?_ ax by' ∅
  intro eq
  subst Y
  rw [src.unitAt_unique mx ax] at by'
  rcases (mem_filter.mp by').2 with e|⟨C,mc,bc⟩
  · exact (mem_sdiff.mp right).2 (e ▸ left)
  obtain ⟨c,sub,ac⟩ := mem_filter.mp mc
  exact sub.2 (lca.2.2.2 C c ac bc)

end
end UMP.HI.PhaseLink.Reduced
