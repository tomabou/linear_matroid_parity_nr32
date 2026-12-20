import UMP.ShellBandProbe

/-! # The recorded path forces its complete grade profile

In a fixed selection of exactly f-p unit records a lower path gives one
row and one column at each crossed band. The common predecessor minor and
the return path give two of each in the remaining bands. These lower
bounds account for every index, including the two outside positions.
Hence no independent test of the grade counts is needed in recovery. -/

namespace UMP.Shell.Chain.Probe
open Finset Matrix

variable {X F : Type*} [Field F] {h p f b : ℕ} {a : X → ℕ}
    {sw : X → X} {r t u x y : X} {M : Matrix X X F}

private def demand (h p f b : ℕ) : ℕ :=
  if p ≤ b ∧ b ≤ f then (if 2*h+1-f ≤ b then 2 else 1) else 0

private theorem total_demand (pf : p ≤ f) (cap : f ≤ 2*h+1-p) (ph : p ≤ h) :
    ∑ b ∈ range (h+1), demand h p f b = f-p+1 := by
  have d : ∑ b ∈ range (h+1), demand h p f b =
      ∑ b ∈ range (h+1), ((if b ∈ Icc p (min h f) then 1 else 0) +
        if b ∈ Icc (2*h+1-f) h then 1 else 0) := by
    apply sum_congr rfl
    intro b mb
    have := mem_range.mp mb
    simp only [demand,mem_Icc,le_min_iff]
    split_ifs <;> omega
  have e (i j : ℕ) (jh : j ≤ h) :
      ∑ b ∈ range (h+1), (if b ∈ Icc i j then 1 else 0) = j+1-i := by
    have sub : Icc i j ⊆ range (h+1) :=
      fun _ m => mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp m).2.trans jh))
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,Nat.card_Icc]
    simp
  rw [d,sum_add_distrib,e _ _ (min_le_left _ _),e _ _ le_rfl]
  omega

variable [Fintype X] [DecidableEq X]

private def Enough (a : X → ℕ) (h b n : ℕ) :=
  n ≤ (atGrade a b).card ∧ n ≤ (atGrade a (2*h+1-b)).card

private theorem exact_profile (size : Fintype.card X = 2*(f-p+1))
    (pf : p ≤ f) (cap : f ≤ 2*h+1-p) (ph : p ≤ h)
    (bound : ∀ b, b ≤ h → Enough a h b (demand h p f b)) :
    Shape a h p f := by
  let band := fun b => atGrade a b ∪ atGrade a (2*h+1-b)
  have sep : (↑(range (h+1)) : Set ℕ).PairwiseDisjoint band := by
    intro b mb c mc ne
    have bh := mem_range.mp mb
    have ch := mem_range.mp mc
    apply disjoint_left.mpr
    intro i i₁ i₂
    simp only [band,mem_union,mem_grade] at i₁ i₂
    omega
  have size_band (b : ℕ) (bh : b ≤ h) :
      (band b).card = (atGrade a b).card + (atGrade a (2*h+1-b)).card := by
    apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro i lo hi
    simp only [mem_grade] at lo hi
    omega
  have lower (b : ℕ) (mb : b ∈ range (h+1)) : 2*demand h p f b ≤ (band b).card := by
    have bh := Nat.le_of_lt_succ (mem_range.mp mb)
    rw [size_band b bh]
    obtain ⟨l,u⟩ := bound b bh
    omega
  have total : ∑ b ∈ range (h+1), 2*demand h p f b = Fintype.card X := by
    rw [← mul_sum,total_demand pf cap ph,size]
  have upper : ∑ b ∈ range (h+1), (band b).card ≤ Fintype.card X := by
    rw [← card_biUnion sep]
    exact card_le_univ _
  have tight (b : ℕ) (bh : b ≤ h) : 2*demand h p f b = (band b).card := by
    have mb : b ∈ range (h+1) := mem_range.mpr (Nat.lt_succ_of_le bh)
    by_contra ne
    have strict := sum_lt_sum lower ⟨b,mb,lt_of_le_of_ne (lower b mb) ne⟩
    omega
  have eq (b : ℕ) (bh : b ≤ h) :
      (atGrade a b).card = demand h p f b ∧
      (atGrade a (2*h+1-b)).card = (atGrade a b).card := by
    obtain ⟨l,u⟩ := bound b bh
    have e := tight b bh
    rw [size_band b bh] at e
    omega
  refine ⟨?_,fun b bh => (eq b bh).1,fun b bh => (eq b bh).2⟩
  have all : (range (h+1)).biUnion band = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_biUnion sep]
    exact total.ge.trans (sum_le_sum lower)
  intro i
  obtain ⟨b,m,w⟩ := mem_biUnion.mp (show i ∈ (range (h+1)).biUnion band from
    all.symm ▸ mem_univ i)
  have := mem_range.mp m
  simp only [band,mem_union,mem_grade] at w
  omega

omit [DecidableEq X] in
private theorem enough_one (tight : Complementary (2*h+1) a M)
    (gu : a u = b) (nz : M u x ≠ 0) : Enough a h b 1 := by
  have := tight _ _ nz
  exact ⟨card_pos.mpr ⟨u,mem_grade.mpr gu⟩,
    card_pos.mpr ⟨x,mem_grade.mpr (by omega)⟩⟩

private theorem enough_two (tight : Complementary (2*h+1) a M)
    (gu : a u = b) (gt : a t = b) (nz : minor M u t x y ≠ 0) : Enough a h b 2 := by
  obtain ⟨ne,gx,gy⟩ := minor_grades tight gu gt nz
  have diff : u ≠ t := fun e => nz (by rw [minor,e,mul_comm,sub_self])
  have pair {i j : X} {v : ℕ} (gi : a i = v) (gj : a j = v) (ij : i ≠ j) :
      2 ≤ (atGrade a v).card := by
    have sub : ({i,j} : Finset X) ⊆ atGrade a v := by simp [insert_subset_iff,gi,gj]
    simpa [ij] using card_le_card sub
  exact ⟨pair gu gt diff,pair (by omega) (by omega) ne⟩

omit [DecidableEq X] in
private theorem enough_reach (tight : Complementary (2*h+1) a M)
    (path : Reach M a sw p r b u) : ∀ m, p ≤ m → m < b → Enough a h m 1 := by
  induction path with
  | start => intros; omega
  | @step n v w _ gv _ nz ih =>
    intro m pm mn
    by_cases e : m = n
    · subst m
      exact enough_one tight gv nz
    · exact ih m pm (by omega)

private theorem enough_tail (tight : Complementary (2*h+1) a M)
    (path : Tail M a sw h b x y) : ∀ m, b < m → m ≤ h → Enough a h m 2 := by
  induction path with
  | middle => intros; omega
  | @step n x y u v _ gx gy nz _ ih =>
    intro m mn mh
    by_cases e : m = n+1
    · subst m
      exact enough_two tight gx gy nz
    · exact ih m (by omega) mh

omit [DecidableEq X] in
/-- The terminal low position and the external probe are already
enough to complete the count. The test itself may vanish. -/
theorem Reach.profile_single (path : Reach M a sw p r f u)
    (tight : Complementary (2*h+1) a M) (size : Fintype.card X = 2*(f-p+1))
    (gu : a u = f) (gt : a t = 2*h+1-f) (pf : p ≤ f) (low : f ≤ h) :
    Shape a h p f := by
  classical
  apply exact_profile size pf (by omega) (by omega)
  intro b bh
  by_cases active : p ≤ b ∧ b ≤ f
  · rw [demand,ite_eq_left active,ite_eq_right (show ¬2*h+1-f ≤ b by omega)]
    by_cases e : b = f
    · subst b
      exact ⟨card_pos.mpr ⟨u,mem_grade.mpr gu⟩,card_pos.mpr ⟨t,mem_grade.mpr gt⟩⟩
    · exact enough_reach tight path b active.1 (by omega)
  · simp [demand,active,Enough]

/-- Two *distinct* high positions suffice. No inequality of their
visible values and no nonzero boundary minor are needed for the count. -/
theorem Reach.profile_double (lower : Reach M a sw p r (2*h+1-f) u)
    (upper : Tail M a sw h (2*h+1-f) x y) (tight : Complementary (2*h+1) a M)
    (size : Fintype.card X = 2*(f-p+1)) (gu : a u = 2*h+1-f) (gt : a t = 2*h+1-f)
    (diff : u ≠ t) (gx : a x = f) (gy : a y = f) (ne : x ≠ y)
    (cap : f ≤ 2*h+1-p) (high : h < f) : Shape a h p f := by
  have pf : p ≤ f := by omega
  apply exact_profile size pf cap (by omega)
  intro b bh
  by_cases active : p ≤ b ∧ b ≤ f
  · rw [demand,ite_eq_left active]
    rcases lt_trichotomy b (2*h+1-f) with lt|eq|gt'
    · rw [ite_eq_right (not_le.mpr lt)]
      exact enough_reach tight lower b active.1 lt
    · subst b
      rw [ite_eq_left le_rfl]
      have pair {i j : X} {v : ℕ} (gi : a i = v) (gj : a j = v) (ij : i ≠ j) :
          2 ≤ (atGrade a v).card := by
        have sub : ({i,j} : Finset X) ⊆ atGrade a v := by simp [insert_subset_iff,gi,gj]
        simpa [ij] using card_le_card sub
      exact ⟨pair gu gt diff,pair (by omega) (by omega) ne⟩
    · rw [ite_eq_left gt'.le]
      exact enough_tail tight upper b gt' bh
  · simp [demand,active,Enough]

omit [DecidableEq X] in
theorem Low.profile (path : Low M a sw r t p f) (tight : Complementary (2*h+1) a M)
    (size : Fintype.card X = 2*(f-p+1)) (pf : p ≤ f) (low : f ≤ h) : Shape a h p f := by
  obtain ⟨u,lower,gu,nz⟩ := path
  have gt : a t = 2*h+1-f := by have := tight _ _ nz; omega
  exact lower.profile_single tight size gu gt pf low

theorem High.profile (path : High M a sw r t h p f) (tight : Complementary (2*h+1) a M)
    (size : Fintype.card X = 2*(f-p+1)) (gt : a t = 2*h+1-f)
    (cap : f ≤ 2*h+1-p) (high : h < f) : Shape a h p f := by
  obtain ⟨u,x,y,lower,gu,nz,upper⟩ := path
  obtain ⟨ne,gx,gy⟩ := minor_grades tight gu gt nz
  have diff : u ≠ t := fun e => nz (by rw [minor,e,mul_comm,sub_self])
  exact lower.profile_double upper tight size gu gt diff (by omega) (by omega) ne cap high

/-- The anchored probe has precisely one pair of external positions.
A path on f-p records thus forces nonsingularity without a shape input. -/
theorem det_of_path (L : Layout a sw r t h p f)
    (tight : Complementary (2*h+1) a M) (skew : ∀ i j, M i j = -M j i)
    (size : Fintype.card X = 2*(f-p+1)) (pf : p ≤ f)
    (path : if f ≤ h then Low M a sw r t p f else High M a sw r t h p f) :
    M.det ≠ 0 := by
  split at path
  · exact reverse_low tight skew (path.profile tight size pf (by assumption)) (by assumption) path
  · exact reverse_high tight skew (path.profile tight size L.probe L.cap (by omega)) L
      (by omega) path

end UMP.Shell.Chain.Probe
