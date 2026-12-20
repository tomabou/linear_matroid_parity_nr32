import UMP.WallProbeSide
import UMP.WallRecordHeight
import UMP.WallWidthLive

/-! # A common table for the residual wall tests

For a fixed parent and length, select one indexed cached record per
child, the uncovered real positions, and the test position. The injection
into the table is independent of the functional tested. No set of joint
child choices is enumerated in constructing the table.
-/

namespace UMP.HI.PhaseLink.Reduced.Static

set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open Shell.ChainWidth UMP.Shell.Border
open scoped symmDiff

variable {F : Type} [Field F] {n r N : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F}

def stageMask (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (m : ℕ) (z : Node n r N) : Bool :=
  (t.labeled z && decide ((setup s Z N).height t z =
     (setup s Z N).height t (lookupTip s Z t j H) + m)) && visibleLocal s Z t j H z

theorem stageMask_eq (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (P : UMP.Selection n) :
    stageMask s Z t j H (localSupport P H).card =
    (fun z => (gate s Z t j (s ∆ P) H).eligible z && visibleLocal s Z t j H z) := by
  let q := (lookupTip s Z t j H,Records.wallBud s Z t j H)
  obtain ⟨mq,lq,rq⟩ := Records.split_read c cut
  funext z
  simp only [stageMask,gate,c.src.local_interior cut P,card_image_of_injective _ realPair_inj]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun ht => ⟨q,mq,lq,rq,ht⟩,?_⟩
  rintro ⟨p,mp,lp,rp,ht⟩
  have same : p = q := (c.reduced_external_buds.unique_split cut).unique
    ⟨mp,fun cr => rp (cr.mp lp)⟩ ⟨mq,fun cr => rq (cr.mp lq)⟩
  rwa [same] at ht

theorem stageMask_inside (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : ℕ) {z} (hz : z ∈ H) :
    stageMask s Z t j H m z =
    (decide ((setup s Z N).height t z = (setup s Z N).height t (lookupTip s Z t j H) + m)
      && visibleLocal s Z t j H z) := by
  simp [stageMask,c.src.covered H cut z hz]

variable (s Z t j H prev)

abbrev ChildSlot :=
  Σ i : ↥(wallKids s Z t j H), Σ k : Fin (capacity i.val + 1),
    Fin (atLength (prev i.val) k.val).length

def directSites :=
  H.filter (fun z => ∀ i : ↥(wallKids s Z t j H), z ∉ i.val)

abbrev Site := ChildSlot s Z t j H prev ⊕ Option ↥(directSites s Z t j H)

abbrev Residual (P : UMP.Selection n) :=
  Named.OpenProbe (region s Z t j (s ∆ P)) (gate s Z t j (s ∆ P) H)
    (kidGate s Z t j (s ∆ P) H)

def cachedColumn (x : ChildSlot s Z t j H prev) :=
  let i := x.1.val
  let k := x.2.1.val
  atVector s Z t j i (prev i) k ((atLength (prev i) k).get x.2.2)

def commonPanel : Matrix (Option (Node n r N ⊕ Node n r N)) (Site s Z t j H prev) F :=
  Matrix.of fun x => Sum.elim (fun i => Named.pad _ F (cachedColumn s Z t j H prev i) x)
    (fun e => if x = e.map (fun z => Named.tag ((setup s Z N).base z.val) z.val) then 1 else 0)

def commonTable (ps : List (Frozen.Pivot (Node n r N))) (m : ℕ)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :=
  Face.Stair.Wall.pull (Named.both (tightTable s Z t j ps) (stageMask s Z t j H m) β)
    (commonPanel s Z t j H prev)

variable {s Z t j H prev}

/-- The index in a child list is computed by lookup, including length zero. -/
def Canonical.record (canonical : Canonical s Z t j H prev P)
    (i : ↥(wallKids s Z t j H)) : ChildSlot s Z t j H prev :=
  let R := localSupport P i.val
  let sub : R ⊆ localSupport univ i.val := filter_subset_filter _ (subset_univ _)
  ⟨i,⟨R.card,Nat.lt_succ_of_le (card_le_card sub)⟩,
    ⟨(atLength (prev i.val) R.card).idxOf R,List.idxOf_lt_length_iff.mpr (canonical i)⟩⟩

theorem Canonical.cached_eq (canonical : Canonical s Z t j H prev P)
    (i : ↥(wallKids s Z t j H)) :
    cachedColumn s Z t j H prev (canonical.record i) =
      atVector s Z t j i.val (prev i.val) (localSupport P i.val).card (localSupport P i.val) := by
  simp only [cachedColumn,record,List.get_eq_getElem,List.getElem_idxOf]

def directSite (z : ↥(Named.uncovered (region s Z t j (s ∆ P)) (gate s Z t j (s ∆ P) H)
    (kidGate s Z t j (s ∆ P) H))) : ↥(directSites s Z t j H) :=
  ⟨z.val,mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp z.property).1).2,
    (mem_filter.mp z.property).2⟩⟩

def Canonical.locate (canonical : Canonical s Z t j H prev P) :
    Residual s Z t j H P → Site s Z t j H prev :=
  Sum.map canonical.record (Option.map directSite)

omit [Field F] in
theorem Canonical.locate_injective (canonical : Canonical s Z t j H prev P) :
    Function.Injective canonical.locate := by
  rintro (i|(_|i)) (k|(_|k)) eq <;> simp [locate] at eq ⊢
  · exact congrArg Sigma.fst eq
  · exact Subtype.ext (congrArg (fun z : ↥(directSites s Z t j H) => z.val) eq)

theorem Canonical.common_submatrix (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    (commonTable s Z t j H prev ps (localSupport P H).card β).submatrix
      canonical.locate canonical.locate = screenMatrix s Z t j ps H prev P β := by
  let u := s ∆ P
  let G := kidGate s Z t j u H
  let w := fun i : ↥(wallKids s Z t j H) => atVector s Z t j i.val (prev i.val)
    (localSupport P i.val).card (localSupport P i.val)
  let panel := Named.openPanel (region s Z t j u) (setup s Z N).base
    (gate s Z t j u H) G w
  have cols (i) : (commonPanel s Z t j H prev).col (canonical.locate i) = panel.col i := by
    funext x
    rcases i with i|(_|z)
    · simp only [Matrix.col_apply,commonPanel,locate,Sum.map_inl,of_apply,Sum.elim_inl,
        canonical.cached_eq]
      rfl
    · rfl
    · rfl
  ext i k
  rw [submatrix_apply,commonTable,stageMask_eq c cut P,Face.Stair.Wall.entry,cols,cols]
  exact (Face.Stair.Wall.entry _ panel i k).symm

/-- No balance, nonzero, or layer hypotheses on the parent are needed. -/
theorem Canonical.screen_iff_minor (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Screen s Z t j ps H prev P β ↔
    ((commonTable s Z t j H prev ps (localSupport P H).card β).submatrix
      canonical.locate canonical.locate).det ≠ 0 := by
  rw [canonical.common_submatrix c cut,canonical.screen_iff_both c cut valid]

theorem Canonical.local_iff_minor (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (sub : P ⊆ localSupport univ H) {m : ℕ} (size : P.card = m) (pos : 0 < m)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Named.LocalTest s Z t j ps H P β ↔
    ((commonTable s Z t j H prev ps m β).submatrix
      canonical.locate canonical.locate).det ≠ 0 := by
  have k := size.symm ▸ pos
  rw [← canonical.recover c cut valid sub k,canonical.screen_iff_minor c cut valid,
    localSupport_of_subset sub,size]

/-- Detection for all true supports, with the number of old pairs fixed. -/
theorem exists_local_iff_minor (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) {m : ℕ} (pos : 0 < m) (k : ℕ)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    (∃ R : UMP.Selection n, R ⊆ localSupport univ H ∧ R.card = m ∧ (R ∩ s).card = k ∧
      Named.LocalTest s Z t j ps H R β) ↔
    ∃ R : UMP.Selection n, R ⊆ localSupport univ H ∧ R.card = m ∧ (R ∩ s).card = k ∧
      ∃ can : Canonical s Z t j H prev R,
        ((commonTable s Z t j H prev ps m β).submatrix can.locate can.locate).det ≠ 0 := by
  constructor
  · rintro ⟨P,sub,size,old,hit⟩
    obtain ⟨R,u,num,side,can,pass⟩ :=
      canonical_detect c cut valid sub (size.symm ▸ pos) β hit
    refine ⟨R,u,num.trans size,side.trans old,can,?_⟩
    rw [can.screen_iff_minor c cut valid,localSupport_of_subset u,num,size] at pass
    exact pass
  · rintro ⟨R,u,size,old,can,hit⟩
    exact ⟨R,u,size,old,(can.local_iff_minor c cut valid u size pos β).mpr hit⟩

open Shell

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Count all stored choices jointly across lengths. One extra slot is
needed for the child with empty support. -/
theorem CorrectAt.slot_count {row : ℕ → Entry n r N F} (ok : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) (cut : H ∈ cuts s Z t j) :
    ∑ a : Fin (capacity H + 1), (atLength row a.val).length ≤ 1 + 4 * capacity H := by
  obtain ⟨q,mq,l,o,_⟩ := c.reduced_external_buds.split _ cut
  have sides (b : Bool) := ok.exitWidth_le c good bound hit cut mq l o b
    (le_refl (capacity H))
  have eq : localSupport (sideSet s true) H = localSupport univ H ∩ s := by
    simpa [sideSet] using local_meet_side univ s H
  have dif : localSupport (sideSet s false) H = localSupport univ H \ s := by
    have e : localSupport univ H ∩ (univ \ s) = localSupport univ H \ s := by ext; simp
    simpa [sideSet,e] using local_meet_side univ (univ \ s) H
  have paid := Nat.add_le_add (sides false) (sides true)
  rw [eq,dif,← mul_add,card_sdiff_add_card_inter] at paid
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,atLength,ite_true,List.length_singleton,
    Nat.succ_ne_zero,ite_false]
  apply Nat.add_le_add_left
  rw [← sum_range (fun i => (row (i+1)).ids.length)]
  refine le_trans (le_of_eq ?_) paid
  simp only [exitWidth,stages,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : i%2 = 0 ∨ i%2 = 1 := by omega
  cases e : (setup s Z N).base q.1 <;> rcases h with h|h <;> simp [h,tipSide,e]

omit [DecidableEq F] in
theorem child_capacity_le (src : Source h t j ps) (H : Wall n r N) :
    ∑ i : ↥(wallKids s Z t j H), capacity i.val ≤ capacity H := by
  let D (i : ↥(wallKids s Z t j H)) := localSupport univ i.val
  have sep : (↑(univ : Finset ↥(wallKids s Z t j H)) : Set _).PairwiseDisjoint D :=
    fun _ _ _ _ ne => src.kid_real_disjoint ne
  change ∑ i, (D i).card ≤ (localSupport univ H).card
  rw [← card_biUnion sep]
  apply card_le_card
  intro x m
  obtain ⟨i,_,a⟩ := mem_biUnion.mp m
  obtain ⟨u,b,mb⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨u,b,(kid_data i).2.1 mb⟩

omit [DecidableEq F] in
theorem child_sites_le (c : Contacts h t j ps) (H : Wall n r N) :
    (directSites s Z t j H).card + (wallKids s Z t j H).card ≤ H.card := by
  let D (i : ↥(wallKids s Z t j H)) := i.val
  have sep : (↑(univ : Finset ↥(wallKids s Z t j H)) : Set _).PairwiseDisjoint D :=
    fun i _ k _ ne => c.src.kid_disjoint i k ne
  have sub : univ.biUnion D ⊆ H := by
    intro z m
    obtain ⟨i,_,a⟩ := mem_biUnion.mp m
    exact (kid_data i).2.1 a
  have sdiff : directSites s Z t j H = H \ univ.biUnion D := by
    ext z
    simp [directSites,D]
  have lower : (wallKids s Z t j H).card ≤ (univ.biUnion D).card := by
    rw [card_biUnion sep]
    have b : ∑ _i : ↥(wallKids s Z t j H), (1 : ℕ) = (wallKids s Z t j H).card := by simp
    rw [← b]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨p,_,l,_⟩ := c.reduced_external_buds.split _ (kid_data i).1
    exact card_pos.mpr ⟨p.1,l⟩
  rw [sdiff]
  exact (Nat.add_le_add_left lower _).trans_eq (card_sdiff_add_card_eq_card sub)

/-- A bound on the actual index type, including all empty child slots
and the probe. It does not bound the cost of evaluating the entries. -/
theorem commonTable_width (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    Fintype.card (Site s Z t j H prev) ≤ H.card + 4 * capacity H + 1 := by
  have slots := sum_le_sum (s := univ) fun (i : ↥(wallKids s Z t j H)) _ =>
    (valid _ (c.child_parent cut i)).slot_count c good bound hit (kid_data i).1
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at slots
  have cap := child_capacity_le c.src H
  have ext := child_sites_le c H
  simp only [Site,ChildSlot,Fintype.card_sum,Fintype.card_option,Fintype.card_coe,
    Fintype.card_sigma,Fintype.card_fin]
  omega

end UMP.HI.PhaseLink.Reduced.Static
