import UMP.HIWallCanonical

/-! # One test position for both sides of a wall

If a zero principal block has half the size of a matrix, every nonzero
permutation term uses only entries incident to this block. In particular
the other diagonal block can be suppressed even on singular inputs.
For a wall we count the residual block after collapsing its children by
signed excess. A child of excess one on its own side contributes precisely
one position, irrespective of the size of its support.
-/

namespace UMP.Shell.ProbeSide

open Matrix Finset

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F]
    {S : Finset X} {M N : Matrix X X F}

private theorem avoids (zero : ∀ i ∈ S, ∀ j ∈ S, M i j = 0)
    (σ : Equiv.Perm X) (nz : ∏ i, M (σ i) i ≠ 0) :
    S.image σ ⊆ univ \ S := by
  intro k m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (prod_ne_zero_iff.mp nz i (mem_univ i)) (zero _ h i hi)⟩

theorem twice_le (zero : ∀ i ∈ S, ∀ j ∈ S, M i j = 0) (nz : M.det ≠ 0) :
    2 * S.card ≤ Fintype.card X := by
  rw [det_apply'] at nz
  obtain ⟨σ,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  have a := card_le_card (avoids zero σ (right_ne_zero_of_mul h))
  rw [card_image_of_injective _ σ.injective,card_sdiff_of_subset (subset_univ _),card_univ] at a
  omega

private theorem touches (half : 2 * S.card = Fintype.card X)
    (zero : ∀ i ∈ S, ∀ j ∈ S, M i j = 0)
    (σ : Equiv.Perm X) (nz : ∏ i, M (σ i) i ≠ 0) (i : X) :
    σ i ∈ S ∨ i ∈ S := by
  have eq : S.image σ = univ \ S := by
    apply eq_of_subset_of_card_le (avoids zero σ nz)
    rw [card_image_of_injective _ σ.injective,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  refine or_iff_not_imp_left.mpr fun out => ?_
  have m : σ i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,out⟩
  rw [← eq] at m
  obtain ⟨k,hk,e⟩ := mem_image.mp m
  exact σ.injective e ▸ hk

theorem det_congr (half : 2 * S.card = Fintype.card X)
    (zero : ∀ i ∈ S, ∀ j ∈ S, M i j = 0)
    (agree : ∀ i j, i ∈ S ∨ j ∈ S → M i j = N i j) :
    M.det = N.det := by
  have zn : ∀ i ∈ S, ∀ j ∈ S, N i j = 0 := fun i hi j hj =>
    (agree i j (.inl hi)).symm.trans (zero i hi j hj)
  rw [det_apply',det_apply']
  refine sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  by_cases m : ∏ i, M (σ i) i = 0
  · by_cases n : ∏ i, N (σ i) i = 0
    · exact m.trans n.symm
    exact prod_congr rfl fun i _ => agree _ _ (touches half zn σ n i)
  exact prod_congr rfl fun i _ => agree _ _ (touches half zero σ m i)

end UMP.Shell.ProbeSide

namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix Face.Stair

variable {V I F : Type} [DecidableEq V] [Fintype I]
    (U : Finset V) (base : V → Bool) (g : Gate V) (G : I → Gate V)

def uncovered := (U ∩ g.H).filter fun z => ∀ i, z ∉ (G i).H

abbrev OpenProbe := I ⊕ Option ↥(uncovered U g G)

def onSide (b : Bool) : OpenProbe U g G → Bool
  | .inl i => (G i).b == b
  | .inr none => false
  | .inr (some z) => base z.val == b

def seats (b : Bool) := univ.filter (fun i => onSide U base g G b i = true)

private def score (b x : Bool) : ℤ := if x = b then 1 else -1

private theorem score_sum (H : Finset V) (b : Bool) :
    ∑ z ∈ U ∩ H, score b (base z) =
      ((inside U H base b).card : ℤ) - (inside U H base (!b)).card := by
  unfold inside
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  cases b <;> cases e : base z <;> simp [score]

theorem seats_excess (sub : ∀ i, (G i).H ⊆ g.H)
    (sep : ∀ i k, i ≠ k → Disjoint (G i).H (G k).H)
    (bal : ∀ i, balance U base (G i)) (b : Bool) :
    2 * ((seats U base g G b).card : ℤ) - Fintype.card (OpenProbe U g G) =
      ((inside U g.H base b).card : ℤ) - (inside U g.H base (!b)).card - 1 := by
  let f (z : V) := score b (base z)
  let C (i : I) := U ∩ (G i).H
  have inP : univ.biUnion C ⊆ U ∩ g.H := by
    intro z m
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact inter_subset_inter (Subset.refl U) (sub i) h
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro i _ k _ ne
    exact (sep i k ne).mono inter_subset_right inter_subset_right
  have out : (U ∩ g.H) \ univ.biUnion C = uncovered U g G := by
    ext
    simp [uncovered,C]
    grind
  have partition := sum_sdiff (f := f) inP
  rw [out,sum_biUnion dis] at partition
  have child (i : I) : ∑ z ∈ C i, f z = score b (G i).b := by
    change ∑ z ∈ U ∩ (G i).H, score b (base z) = _
    rw [score_sum]
    have a := bal i
    unfold balance at a
    cases b <;> cases e : (G i).b <;> simp [e,score] at a ⊢ <;> omega
  simp_rw [child] at partition
  rw [← score_sum]
  change _ = ∑ z ∈ U ∩ g.H, f z - 1
  rw [← partition]
  let cost (i : OpenProbe U g G) := 2 * (if onSide U base g G b i then (1 : ℤ) else 0) - 1
  have total : ∑ i, cost i =
      2 * ((seats U base g G b).card : ℤ) - Fintype.card (OpenProbe U g G) := by
    simp only [cost,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,
      mul_one,seats]
  rw [← total,Fintype.sum_sum_type,Fintype.sum_option]
  have left (i : I) : cost (.inl i) = score b (G i).b := by
    simp [cost,onSide,score]
    split <;> decide
  have right (z : ↥(uncovered U g G)) : cost (.inr (some z)) = f z.val := by
    simp [cost,onSide,f,score]
    split <;> decide
  have empty : cost (.inr none) = -1 := by simp [cost,onSide]
  simp_rw [left,right,empty]
  rw [sum_coe_sort]
  omega

def probeName : Option ↥(uncovered U g G) → Option (V ⊕ V) :=
  Option.map fun z => tag (base z.val) z.val

theorem probe_equiv (h : balance U base g) :
    ∃ e : Option ↥(uncovered U g G) ≃ Outside h G,
      ∀ k, address h (e k).val = probeName U base g G k := by
  have inj : Function.Injective (probeName U base g G) := by
    intro a b e
    cases a <;> cases b <;> simp [probeName] at e ⊢
    apply Subtype.ext
    have eq (z : V) : Sum.elim id id (tag (base z) z) = z := by
      cases d : base z <;> simp [tag]
    simpa only [eq] using congrArg (Sum.elim id id) e
  have lift (k : Option ↥(uncovered U g G)) :
      ∃ e : Outside h G, address h e.val = probeName U base g G k := by
    rw [outside_range]
    cases k with
    | none => exact .inl rfl
    | some z =>
      obtain ⟨p,m⟩ := mem_filter.mp z.property
      exact .inr ⟨z.val,(mem_inter.mp p).2,m,(mem_inter.mp p).1,rfl⟩
  choose f hf using lift
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro i k eq
    apply inj
    rw [← hf i,← hf k,eq]
  · intro e
    have hit := (outside_range h G (address h e.val)).mp ⟨e,rfl⟩
    suffices ∃ k, probeName U base g G k = address h e.val by
      obtain ⟨k,a⟩ := this
      exact ⟨k,Subtype.ext (address_inj h ((hf k).trans a))⟩
    rcases hit with d|⟨z,p,m,s,d⟩
    · exact ⟨none,d.symm⟩
    · exact ⟨some ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨s,p⟩,m⟩⟩,d⟩

variable [Field F] (A : V → V → F) (mask : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)
    (w : I → V ⊕ V → F)

/-- Unlike 'full', the parent side does not enter the probe coefficients. -/
def both : Matrix (Option (V ⊕ V)) (Option (V ⊕ V)) F := Matrix.of fun
  | some x, some y => Cuts.alt (Matrix.of A) x y
  | some x, none => if mask (Sum.elim id id x) then β (Pi.single x 1) else 0
  | none, some y => -(if mask (Sum.elim id id y) then β (Pi.single y 1) else 0)
  | none, none => 0

def openPanel : Matrix (Option (V ⊕ V)) (OpenProbe U g G) F :=
  Matrix.of fun x => Sum.elim (fun i => pad V F (w i) x)
    (fun e => if x = probeName U base g G e then 1 else 0)

private theorem openPanel_side (fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b)
    {b : Bool} {i : OpenProbe U g G} (s : i ∈ seats U base g G b)
    {x} (m : openPanel U base g G w x i ≠ 0) :
    ∃ y, x = some y ∧ Cuts.side y = b := by
  have p := (mem_filter.mp s).2
  rcases i with i|(_|z)
  · cases x with
    | none => exact (m rfl).elim
    | some y => exact ⟨y,rfl,(fits i y m).trans (by simpa [onSide] using p)⟩
  · simp [onSide] at p
  · have eq : x = some (tag (base z.val) z.val) := by
      by_contra d
      simp [openPanel,probeName,d] at m
    have d : base z.val = b := by simpa [onSide] using p
    exact ⟨_,eq,by rw [d]; cases b <;> simp [tag,Cuts.side]⟩

variable [Fintype V]

def bothTest := Wall.pull (both A mask β) (openPanel U base g G w)

theorem both_zero (fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b)
    (b : Bool) (i) (m : i ∈ seats U base g G b) (j) (n : j ∈ seats U base g G b) :
    bothTest U base g G A mask β w i j = 0 := by
  rw [bothTest,Wall.entry]
  simp only [dotProduct,mulVec,Finset.mul_sum,Matrix.col_apply]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hx : openPanel U base g G w x i = 0
  · rw [hx,zero_mul]
  by_cases hy : openPanel U base g G w y j = 0
  · rw [hy,mul_zero,mul_zero]
  obtain ⟨u,rfl,s⟩ := openPanel_side U base g G w fits m hx
  obtain ⟨v,rfl,t⟩ := openPanel_side U base g G w fits n hy
  have eq := s.trans t.symm
  cases u <;> cases v <;> simp [Cuts.side,both,Cuts.alt] at eq ⊢

theorem both_agree (fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b)
    (b : Bool) (i j) (m : i ∈ seats U base g G b ∨ j ∈ seats U base g G b) :
    bothTest U base g G A mask β w i j =
    Wall.pull (full A mask β b) (openPanel U base g G w) i j := by
  rw [bothTest,Wall.entry,Wall.entry]
  simp only [dotProduct,mulVec,Finset.mul_sum,Matrix.col_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : openPanel U base g G w x i = 0
  · simp only [hx,zero_mul]
  by_cases hy : openPanel U base g G w y j = 0
  · simp only [hy,mul_zero]
  have eq : both A mask β x y = full A mask β b x y := by
    rcases m with s|s
    · obtain ⟨u,rfl,t⟩ := openPanel_side U base g G w fits s hx
      cases y <;> simp [both,full,probeAt,t]
    · obtain ⟨v,rfl,t⟩ := openPanel_side U base g G w fits s hy
      cases x <;> simp [both,full,probeAt,t]
  rw [eq]

variable [DecidableEq I]

/-- Equality of the determinants including singular and cancelling cases. -/
theorem both_det (sub : ∀ i, (G i).H ⊆ g.H)
    (sep : ∀ i k, i ≠ k → Disjoint (G i).H (G k).H)
    (bal : ∀ i, balance U base (G i))
    (fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b)
    (h : balance U base g) :
    (bothTest U base g G A mask β w).det = (full_test h A mask β G w).det := by
  have half : 2 * (seats U base g G g.b).card = Fintype.card (OpenProbe U g G) := by
    have a := seats_excess U base g G sub sep bal g.b
    unfold balance at h
    omega
  rw [Shell.ProbeSide.det_congr half (both_zero U base g G A mask β w fits g.b)
    (both_agree U base g G A mask β w fits g.b)]
  obtain ⟨e,site⟩ := probe_equiv U base g G h
  let f := Equiv.sumCongr (Equiv.refl I) e
  have col (i) : (openPanel U base g G w).col i = (panel h G w).col (f i) := by
    funext x
    cases i <;> simp [f,openPanel,panel,site]
  rw [← det_submatrix_equiv_self f (full_test h A mask β G w)]
  congr 1
  ext i j
  rw [submatrix_apply,full_test,Wall.entry,Wall.entry,col,col]

theorem both_excess_le (sub : ∀ i, (G i).H ⊆ g.H)
    (sep : ∀ i k, i ≠ k → Disjoint (G i).H (G k).H)
    (bal : ∀ i, balance U base (G i))
    (fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b)
    (nz : (bothTest U base g G A mask β w).det ≠ 0) (b : Bool) :
    ((inside U g.H base b).card : ℤ) - (inside U g.H base (!b)).card ≤ 1 := by
  have a := seats_excess U base g G sub sep bal b
  have bnd := Shell.ProbeSide.twice_le (both_zero U base g G A mask β w fits b) nz
  omega

end UMP.HI.PhaseLink.Reduced.Named

namespace UMP.HI.PhaseLink.Reduced

set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open Shell.ChainWidth UMP.Shell.Border
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)}

namespace Static
variable {prev : Cache n r N F}

/-- Use a single unrestricted test slot, without first deciding balance. -/
def screenMatrix (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) (P : UMP.Selection n)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :=
  let u := s ∆ P
  let g := gate s Z t j u H
  let sh := fun z => g.eligible z && visibleLocal s Z t j H z
  Named.bothTest (region s Z t j u) (setup s Z N).base g (kidGate s Z t j u H)
    (tightTable s Z t j ps) sh β
    (fun i => atVector s Z t j i.val (prev i.val)
      (localSupport P i.val).card (localSupport P i.val))

theorem Canonical.child_fits (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (i : ↥(wallKids s Z t j H)) :
    let u := s ∆ P
    let G := kidGate s Z t j u H
    let w := atVector s Z t j i.val (prev i.val)
      (localSupport P i.val).card (localSupport P i.val)
    Named.balance (region s Z t j u) (setup s Z N).base (G i) ∧
      ∀ x, w x ≠ 0 → Cuts.side x = (G i).b := by
  intro u G w
  have sub : localSupport P i.val ⊆ localSupport univ i.val :=
    filter_subset_filter _ (subset_univ _)
  have nz := valid.alive c cut i _ sub (canonical i)
  obtain ⟨a,eq⟩ := (valid _ (c.child_parent cut i)).vector c (kid_data i).1
    (card_le_card sub) (canonical i)
  have read := c.src.kid_read (P := P) i
  dsimp only at read
  rw [← read] at nz eq
  refine ⟨(Named.read_balance _ _ _ _ _ _ nz).1,?_⟩
  intro x m
  have ch := congrFun eq x
  rw [Pi.smul_apply,smul_eq_mul] at ch
  dsimp only [w] at m
  rw [ch] at m
  have non := right_ne_zero_of_mul m
  obtain ⟨z,_,rfl,_⟩ := Named.read_support _ _ _ _ _ _ non
  change Cuts.side (Named.tag (G i).b z) = (G i).b
  cases d : (G i).b <;> simp [Named.tag,Cuts.side]

theorem Canonical.screen_iff_both (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Screen s Z t j ps H prev P β ↔ (screenMatrix s Z t j ps H prev P β).det ≠ 0 := by
  let u := s ∆ P
  let g := gate s Z t j u H
  let G := kidGate s Z t j u H
  let U := region s Z t j u
  let base := (setup s Z N).base
  let sh := fun z => g.eligible z && visibleLocal s Z t j H z
  let w := fun i : ↥(wallKids s Z t j H) => atVector s Z t j i.val (prev i.val)
    (localSupport P i.val).card (localSupport P i.val)
  have sub : ∀ i, (G i).H ⊆ g.H := fun i => (kid_data i).2.1
  have sep : ∀ i k, i ≠ k → Disjoint (G i).H (G k).H := c.src.kid_disjoint
  have kid := canonical.child_fits c cut valid
  have bal : ∀ i, Named.balance U base (G i) := fun i => (kid i).1
  have fits : ∀ i x, w i x ≠ 0 → Cuts.side x = (G i).b := fun i => (kid i).2
  have eq := Named.both_det U base g G (tightTable s Z t j ps) sh β w sub sep bal fits
  change (∃ a : Named.balance U base g,
    (Named.full_test a (tightTable s Z t j ps) sh β G w).det ≠ 0) ↔
      (Named.bothTest U base g G (tightTable s Z t j ps) sh β w).det ≠ 0
  constructor
  · rintro ⟨a,nz⟩
    rwa [eq a]
  intro nz
  have bound := Named.both_excess_le U base g G (tightTable s Z t j ps) sh β w sub sep bal fits nz
  have a : Named.balance U base g := by
    rw [balance_iff_excess]
    obtain ⟨e,me,l,out,_⟩ := c.src.dummy_labels.1 H cut
    have parity := c.src.wall_excess cut me l out P
    change Chart.excess base U g.H = 1 ∨ Chart.excess base U g.H = -1
    have p := bound true
    have q := bound false
    simp only [Bool.not_true,Bool.not_false] at p q
    rw [excess_inside]
    rw [excess_inside] at parity
    change ((inside U g.H base true).card : ℤ) - (inside U g.H base false).card = _ at parity
    omega
  exact ⟨a,by rwa [← eq a]⟩

end Static
end UMP.HI.PhaseLink.Reduced
