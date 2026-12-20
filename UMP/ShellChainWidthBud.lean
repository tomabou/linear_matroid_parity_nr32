import UMP.ShellChainWidthTerm

/-! # Charging a visible bud on an edge of the actual positive-cut tree -/

namespace UMP.Shell.ChainWidth
open Finset Frozen

variable {V : Type} [DecidableEq V] {M U : Finset (V × V)} {C H : Finset V}
    {b : V → Bool} {D : Chart V}

theorem side_sub (b : V → Bool) (U : Finset (V × V)) (le : C ⊆ H) :
    side b C U ⊆ side b H U := by
  intro e m
  obtain ⟨h,t⟩ := mem_filter.mp m
  obtain ⟨i,x,y⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,le x,le y⟩,t⟩

theorem side_pos {K P : Finset V} (lam : D.Laminar)
    (c : C ∈ D.cuts) (k : K ∈ D.cuts) (h : D.Parent C H) (p : D.Parent K P)
    (ne : C ≠ K) (b : V → Bool) (U : Finset (V × V)) :
    side b H U ⊆ side b K U ∨ side b P U ⊆ side b C U ∨
      Disjoint (side b C U) (side b K U) := by
  by_cases s : C ⊆ K
  · exact .inl (side_sub b U (h.2 _ k (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩)))
  by_cases t : K ⊆ C
  · exact .inr (.inl (side_sub b U (p.2 _ c (Finset.ssubset_iff_subset_ne.mpr ⟨t,ne.symm⟩))))
  right
  right
  apply disjoint_left.mpr
  intro e ce ke
  have left := (mem_filter.mp (mem_filter.mp ce).1).2.1
  have right := (mem_filter.mp (mem_filter.mp ke).1).2.1
  exact t ((lam C c K k e.1 left right).resolve_left s)

theorem meet_side (b : V → Bool) (H : Finset V) (inc : M ⊆ U) :
    M ∩ side b H U = side b H M := by
  ext e
  simp only [mem_inter,side,interior,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩,
    fun h => ⟨h.1.1,⟨inc h.1.1,h.1.2⟩,h.2⟩⟩

variable [Fintype V]

/-- A single crossing term with the child bud exposed in its parent.
No width, surplus equation, parent deadline gap or nesting of the
projected pair sets is part of the witness. -/
structure BudTerm (D : Chart V) (b : V → Bool) (U : Finset (V × V))
    (C H : Finset V) where
  S : Support V
  M : Finset (V × V)
  sub : S.real ⊆ U
  adm : D.Admissible S
  matching : Matches S.vertices M
  once : ∀ W ∈ D.cuts, boundary W M = 1
  tight : ∀ q ∈ interior H M, D.slack q = 0
  bi : ∀ q ∈ interior H M, b q.1 ≠ b q.2
  aux : ∀ q ∈ S.dummy, b q.1 ≠ b q.2
  mono : ∀ q ∈ S.real, b q.1 = b q.2
  p : V × V
  q : V × V
  e : V × V
  f : V × V
  parentTip : p ∈ S.dummy
  parentSplit : Cross H p
  childTip : q ∈ S.dummy
  inChild : q.1 ∈ C
  outside : q.2 ∉ C
  cm : e ∈ M
  cx : Cross C e
  hm : f ∈ M
  hx : Cross H f
  outlet : exposed H f = q.2
  selected : b q.2 = true
  awake : 0 < (interior C S.real).card
  nonneg : 0 ≤ D.level (exposed H p)
  parentRange : ∀ x ∈ H, D.level (exposed H p) ≤ D.level x
  childRange : ∀ x ∈ C, D.level x ≤ D.nodeTime C - D.level q.1

def BudTerm.charge (a : BudTerm D b U C H) (lam : D.Laminar)
    (c : C ∈ D.cuts) (h : H ∈ D.cuts) (par : D.Parent C H) :
    Terminal (side b C U) (side b H U) := by
  have split : Cross C a.q := fun eq => a.outside (eq.mp a.inChild)
  have eq : exposed C a.q = a.q.1 := ite_eq_left a.inChild
  have cross := a.aux _ a.childTip
  have atTip : bit b (exposed C a.q) = 0 := by
    rw [eq,bit,ite_eq_right (fun x => cross (x.trans a.selected.symm))]
  have atBud : bit b (exposed H a.f) = 1 := by simp [a.outlet,bit,a.selected]
  have included : interior C a.M ⊆ interior H a.M := by
    intro e he
    obtain ⟨m,x,y⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m,par.1.1 x,par.1.1 y⟩
  have first := count_term a.adm.cover a.matching (a.adm.outside C c) (a.adm.no_split C c)
    (a.adm.one_split C c) (a.once C c) (fun q m => a.bi q (included m)) a.aux a.mono a.cm a.cx a.childTip split
  have last := count_term a.adm.cover a.matching (a.adm.outside H h) (a.adm.no_split H h)
    (a.adm.one_split H h) (a.once H h) a.bi a.aux a.mono a.hm a.hx a.parentTip a.parentSplit
  rw [atTip] at first
  rw [atBud] at last
  have low := open_height a.adm a.matching a.once lam c
    (fun q m => a.tight q (included m)) a.cm a.cx a.childTip split
  have high := open_height a.adm a.matching a.once lam h a.tight a.hm a.hx a.parentTip a.parentSplit
  unfold count at low high
  rw [eq] at low
  rw [a.outlet] at high
  have least : D.LCA a.q.1 a.q.2 H := by
    refine ⟨h,par.1.1 a.inChild,a.outlet ▸ exposed_mem a.hx,?_⟩
    intro K k x y
    have ns : ¬ K ⊆ C := fun sub => a.outside (sub y)
    exact par.2 K k ⟨(lam C c K k _ a.inChild x).resolve_right ns,ns⟩
  have stamp := a.adm.dummy_levels _ a.childTip
  rw [Chart.slack,least.time] at stamp
  have gate := a.parentRange _ (par.1.1 a.inChild)
  have roof := a.childRange _ (exposed_mem a.cx)
  have gap := par.time c
  have pos := a.adm.positive C c
  have nonneg := a.nonneg
  have awake := a.awake
  have subset (W) : (side b W a.S.real).card ≤ (interior W a.S.real).card :=
    card_le_card (filter_subset _ _)
  have subC := subset C
  have subH := subset H
  refine ⟨(D.level a.q.1).toNat,(D.level (exposed H a.p)).toNat,
    (D.nodeTime C).toNat,(D.nodeTime H).toNat,a.S.real,
    (interior C a.S.real).card - (side b C a.S.real).card,
    (interior H a.S.real).card - (side b H a.S.real).card,
    bit b (exposed C a.e),bit b (exposed H a.p),
    bit_bound _ _,bit_bound _ _,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [meet_side _ _ a.sub]
  all_goals omega


/-- Terminal buds may be witnessed by different supports and matchings.
There is no simultaneous-usage hypothesis. -/
def treeBuds (K : Finset V) {n : ℕ} (C H : Fin n → Finset V) (lam : D.Laminar)
    (names : Function.Injective C) (child : ∀ i, C i ∈ D.cuts) (parent : ∀ i, H i ∈ D.cuts)
    (edge : ∀ i, D.Parent (C i) (H i)) (inRoot : ∀ i, H i ⊆ K)
    (term : ∀ i, BudTerm D b U (C i) (H i)) : Buds (side b K U) where
  n := n
  child i := side b (C i) U
  parent i := side b (H i) U
  sub i := side_sub b U (edge i).1.1
  placed i := side_sub b U (inRoot i)
  position i j ne := side_pos lam (child i) (child j) (edge i) (edge j) (fun eq => ne (names eq)) b U
  witness i := (term i).charge lam (child i) (parent i) (edge i)

theorem tree_width (K : Finset V) {n : ℕ} (C H : Fin n → Finset V) (lam : D.Laminar)
    (names : Function.Injective C) (child : ∀ i, C i ∈ D.cuts) (parent : ∀ i, H i ∈ D.cuts)
    (edge : ∀ i, D.Parent (C i) (H i)) (inRoot : ∀ i, H i ⊆ K)
    (term : ∀ i, BudTerm D b U (C i) (H i)) : n ≤ 2 * (side b K U).card :=
  (treeBuds K C H lam names child parent edge inRoot term).bound


variable {F : Type} [Field F]

/-- The longest true offset fixes all side charges. Its term can close
artificially at the enclosing bud, with no requirement on that edge. -/
def ofTerm {S : Support V} {p e : V × V} (sub : S.real ⊆ U)
    (a : D.Admissible S) (h : H ∈ D.cuts) (matching : Matches S.vertices M)
    (one : boundary H M = 1) (bi : ∀ q ∈ interior H M, b q.1 ≠ b q.2)
    (aux : ∀ q ∈ S.dummy, b q.1 ≠ b q.2)
    (mono : ∀ q ∈ S.real, b q.1 = b q.2)
    (m : e ∈ M) (xe : Cross H e) (mp : p ∈ S.dummy) (xp : Cross H p)
    (B : Buds (side b H U)) (offset : Raw (side b H U) B.n → ℕ)
    (dim : ℕ → ℕ) (v : ∀ i, Fin (dim i) → ↥(layer offset i) → F)
    (ind : ∀ i, LinearIndependent F (v i)) : Packet F (side b H U) where
  B := B
  offset := offset
  tip := bit b (exposed H p)
  exitSide := bit b (exposed H e)
  bt := bit_bound _ _
  bu := bit_bound _ _
  selected := side b H S.real
  inSide := by rw [← meet_side b H sub]; exact inter_subset_right
  outsideSide := (interior H S.real).card - (side b H S.real).card
  matchCount := by
    have eq := count_term a.cover matching (a.outside H h) (a.no_split H h)
      (a.one_split H h) one bi aux mono m xe mp xp
    have le : (side b H S.real).card ≤ (interior H S.real).card := card_le_card (filter_subset _ _)
    omega
  dim := dim
  vectors := v
  independent := ind

def tops (D : Chart V) [DecidablePred D.Top] := D.cuts.filter D.Top

omit [Fintype V] in
/-- Width on the actual root children, including the direct pairs
outside all children. Each option is counted with both endpoints. -/
theorem root_width [DecidablePred D.Top] (lam : D.Laminar) (b : V → Bool) (U : Finset (V × V))
    (P : ∀ H, Packet F (side b H U)) :
    let K := tops D
    let pairs := fun H => side b H U
    let T := U.filter fun q => b q.1 = true
    let direct := T \ K.biUnion pairs
    2 * (direct.card + stepCount K pairs P) ≤ 2 * T.card ∧
    2 * (direct.card + choiceCount K pairs P) ≤ 10 * T.card := by
  intro K pairs T direct
  have sub : K.biUnion pairs ⊆ T := by
    intro q mq
    obtain ⟨H,_,m⟩ := mem_biUnion.mp mq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have dis : ∀ i ∈ K, ∀ j ∈ K, ∀ x ∈ pairs i, x ∈ pairs j → i = j := by
    intro i hi j hj e ei ej
    obtain ⟨mi,ti⟩ := mem_filter.mp hi
    obtain ⟨mj,tj⟩ := mem_filter.mp hj
    have x := (mem_filter.mp (mem_filter.mp ei).1).2.1
    have y := (mem_filter.mp (mem_filter.mp ej).1).2.1
    rcases lam i mi j mj e.1 x y with s|s
    · exact ti j mj s
    · exact (tj i mi s).symm
  obtain ⟨l,w⟩ := side_width K pairs P (K.biUnion pairs)
    (fun i hi _ m => mem_biUnion.mpr ⟨i,hi,m⟩) dis
  have size : direct.card = T.card - (K.biUnion pairs).card := card_sdiff_of_subset sub
  have bound := card_le_card sub
  constructor <;> omega


omit [Fintype V] [DecidableEq V] in
/-- Keep just the slots of one layer. A single nonzero entry needs a
representative slot, even if no one support sees every slot in the layer. -/
theorem restrict_basis {X : Type} {n : ℕ} {x : Fin n → V → F}
    (lin : LinearIndependent F x) (atSlot : X → V)
    (support : ∀ i z, x i z ≠ 0 → ∃ a, atSlot a = z) :
    LinearIndependent F (fun i a => x i (atSlot a)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c vanish
  apply Fintype.linearIndependent_iff.mp lin c
  ext z
  by_cases h : ∃ i, x i z ≠ 0
  · obtain ⟨i,ne⟩ := h
    obtain ⟨a,rfl⟩ := support i z ne
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun vanish a
  · rw [Finset.sum_apply,Pi.zero_apply]
    exact sum_eq_zero fun i _ => by
      rw [Pi.smul_apply,not_ne_iff.mp (fun ne => h ⟨i,ne⟩),smul_zero]

omit [Fintype V] in
/-- Basic-side estimate after restoring direct pairs and allowing a copy
of the entrance for each possible exit. The map encodes the labels of
the basic real pairs as distinct elements of the input selection. -/
theorem root_basic [DecidablePred D.Top] {n r : ℕ}
    {A : PairMatrix F r n} {s : UMP.Selection n} (ind : Independent A s)
    (lam : D.Laminar) (b : V → Bool) (U : Finset (V × V))
    (P : ∀ H, Packet F (side b H U))
    (label : ↥(U.filter fun q => b q.1 = true) ↪ ↥s) :
    let K := tops D
    let pairs := fun H => side b H U
    let T := U.filter fun q => b q.1 = true
    let direct := T \ K.biUnion pairs
    2 * (direct.card + stepCount K pairs P) ≤ r ∧
    2 * (direct.card + choiceCount K pairs P) ≤ 5 * r := by
  have lim := Fintype.card_le_of_embedding label
  rw [Fintype.card_coe,Fintype.card_coe] at lim
  have rank := ind.bound
  obtain ⟨steps,opts⟩ := root_width lam b U P
  constructor <;> omega

end UMP.Shell.ChainWidth
