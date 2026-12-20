import UMP.CoverSeparate

/-!
# Completeness for a fixed guard and disjoint row certificates

The components have minimum capacity among partitions in which each
uncovered support is monochromatic. In particular, any passing disjoint
block certificate also passes automatic separation with the same guard.
-/

namespace UMP.Cover.Separate
open Dictionary Blocks Finset

section Colors
variable {X Y : Type} [Fintype Y] [DecidableEq Y] (c : X → Y)

def colorCapacity (rows : List X) :=
  ∑ y, (rows.filter fun x => decide (c x = y)).length / 2

theorem colorCapacity_perm {l r : List X} (h : l.Perm r) :
    colorCapacity c l = colorCapacity c r :=
  Finset.sum_congr rfl fun _ _ => congrArg (· / 2) (List.Perm.filter _ h).length_eq

theorem colorCapacity_add (l r : List X) :
    colorCapacity c l + colorCapacity c r ≤ colorCapacity c (l ++ r) := by
  unfold colorCapacity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [List.filter_append,List.length_append]
  exact Nat.div_add_div_le_add_div

theorem capacity_le_colors (P : List (List X)) (hc : Uniform c P) :
    capacity P ≤ colorCapacity c P.flatten := by
  induction P with
  | nil => simp [capacity]
  | cons B P ih =>
    have hB : B.length / 2 ≤ colorCapacity c B := by
      cases B with
      | nil => simp
      | cons x xs =>
        let b := x :: xs
        have he : (b.filter fun z => decide (c z = c x)) = b :=
          List.filter_eq_self.mpr fun y hy => decide_eq_true
            (hc _ List.mem_cons_self y hy x List.mem_cons_self)
        have hl := single_le_sum
          (f := fun y => (b.filter fun z => decide (c z = y)).length / 2)
          (fun _ _ => Nat.zero_le _) (mem_univ (c x))
        rw [he] at hl
        exact hl
    rw [List.flatten_cons]
    exact (Nat.add_le_add hB
      (ih (fun C hC => hc C (List.mem_cons_of_mem B hC)))).trans (colorCapacity_add c B _)

end Colors

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}
    (M : Matrix (Index s Z) (Fin n × Bool) F) (R : Rows s Z)

theorem minimum_capacity {Y : Type} [Fintype Y] [DecidableEq Y] (c : Index s Z → Y)
    (hc : ∀ j, hit M R j = false → ∀ x, support M R j x = true →
      ∀ y, support M R j y = true → c x = c y) :
    capacity (generate M R) ≤ colorCapacity c (Blocks.order s Z) :=
  (capacity_le_colors c _ (generate_refines M R c hc)).trans_eq
    (colorCapacity_perm c (generate_perm M R))

theorem order_nodup (s : Selection n) (Z : Finset (Fin r)) : (Blocks.order s Z).Nodup := by
  have he : (Blocks.order s Z).toFinset = univ :=
    eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (Blocks.order_full x)
  have hc : (Blocks.order s Z).toFinset.card = (Blocks.order s Z).length := by
    rw [he]
    simp [Blocks.order,Index,mul_two,add_assoc]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦Blocks.order s Z⟧)).mp hc

theorem colors_le {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι] (rows : List X)
    (hr : rows.Nodup) (B : ι → Finset X) (I : Finset ι) (c : X → ↥I ⊕ X)
    (hc : ∀ x, ∀ i : ↥I, c x = .inl i → x ∈ B i.val)
    (ho : ∀ x y, c x = .inr y → x = y) :
    colorCapacity c rows ≤ ∑ i ∈ I, (B i).card / 2 := by
  let k := fun y => (rows.filter fun x => decide (c x = y)).length / 2
  have aux (y) (S : Finset X) (h : ∀ x, c x = y → x ∈ S) : k y ≤ S.card / 2 := by
    unfold k
    apply Nat.div_le_div_right
    rw [← List.toFinset_card_of_nodup (hr.filter _)]
    apply Finset.card_le_card
    intro x hx
    exact h _ (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
  change ∑ y, k y ≤ _
  rw [Fintype.sum_sum_type]
  have hz (x : X) : k (.inr x) = 0 := by
    have h := aux (.inr x) {x} (fun y hy => mem_singleton.mpr (ho y x hy))
    rw [card_singleton] at h
    omega
  simp only [hz,sum_const_zero,Nat.add_zero]
  rw [← sum_coe_sort I]
  exact sum_le_sum fun i _ => aux (.inl i) (B i.val) (fun x => hc x i)

theorem fits_contains (B : Rows s Z) (j : Fin n) (hf : fits M R B j)
    (x : Index s Z) (hx : support M R j x) : x ∈ B := by
  have h := of_decide_eq_true (List.all_eq_true.mp hf x (Blocks.order_full x))
  obtain ⟨hR,he⟩ := of_decide_eq_true hx
  refine (h.resolve_left hR).resolve_right ?_
  exact fun hz => he.elim (fun e => e hz.1) (fun e => e hz.2)

/-- The automatic test accepts every certificate using disjoint blocks for
the same guard. Rows absent from the supplied blocks receive unique colors. -/
theorem test_of_check {ι : Type} (B : ι → Rows s Z) (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (B i) (B k))
    (ok : Blocks.check M R B I) : test M R := by
  classical
  let covered := fun x => ∃ i : ↥I, x ∈ B i.val
  let c := fun x => if h : covered x then Sum.inl h.choose else Sum.inr x
  have hc (x) (i : ↥I) : c x = .inl i ↔ x ∈ B i.val := by
    unfold c
    split
    · rename_i hx
      rw [Sum.inl.injEq]
      constructor
      · rintro rfl
        exact hx.choose_spec
      · intro hi
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (hd _ hx.choose.property _ i.property hne)
          hx.choose_spec hi
    · rename_i hx
      exact iff_of_false (by simp) (fun hi => hx ⟨i,hi⟩)
  have ho (x y) (he : c x = .inr y) : x = y := by
    unfold c at he
    split at he
    · contradiction
    · exact Sum.inr.inj he
  simp only [Blocks.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,List.mem_finRange,forall_true_left] at ok
  have hu (j) (hj : hit M R j = false) (x) (hx : support M R j x)
      (y) (hy : support M R j y) : c x = c y := by
    obtain ⟨i,hi,hf⟩ := (ok.2 j).resolve_left (by simp [hj])
    have he (z) (hz : support M R j z) : c z = .inl ⟨i,hi⟩ :=
      (hc z ⟨i,hi⟩).mpr (fits_contains M R _ _ hf z hz)
    exact (he x hx).trans (he y hy).symm
  have hm := minimum_capacity M R c hu
  have hb := colors_le _ (order_nodup s Z) B I c (fun x i => (hc x i).mp) ho
  exact decide_eq_true ((Nat.add_le_add_left (hm.trans hb) _).trans ok.1)

theorem fits_of_contains (B : Rows s Z) (j : Fin n)
    (hc : ∀ x, support M R j x → x ∈ B) : fits M R B j := by
  apply List.all_eq_true.mpr
  intro x _
  apply decide_eq_true
  by_cases hR : x ∈ R
  · exact Or.inl hR
  right
  by_cases hB : x ∈ B
  · exact Or.inl hB
  have hn := mt (hc x) hB
  simp [support,hR] at hn
  exact Or.inr hn

/-- An exact decision procedure for disjoint row certificates at a fixed guard. -/
theorem test_iff_disjoint :
    test M R ↔ ∃ m : ℕ, ∃ B : Fin m → Rows s Z,
      (∀ i k, i ≠ k → Disjoint (B i) (B k)) ∧ Blocks.check M R B univ := by
  constructor
  · intro ok
    let P := generate M R
    let B := fun i => (P.get i).toFinset
    have hn : P.flatten.Nodup := (generate_perm M R).nodup_iff.mpr (order_nodup s Z)
    have disj (i k : Fin P.length) (h : i < k) : Disjoint (B i) (B k) := by
      have hd := List.pairwise_iff_get.mp (List.nodup_flatten.mp hn).2 i k h
      exact Finset.disjoint_left.mpr fun _ hi hk =>
        hd (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hk)
    refine ⟨P.length,B,?_,?_⟩
    · intro i k h
      rcases lt_or_gt_of_ne h with hl|hg
      · exact disj i k hl
      · exact (disj k i hg).symm
    simp only [Blocks.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,List.mem_finRange,forall_true_left]
    refine ⟨(Nat.add_le_add_left (capacity_bound P) _).trans (of_decide_eq_true ok),?_⟩
    intro j
    by_cases hj : hit M R j
    · exact Or.inl hj
    have hm : j ∈ remaining M R := by simp [remaining,hj]
    obtain ⟨C,hC,hp⟩ := components_cover (support M R) (Blocks.order s Z)
      Blocks.order_full _ j hm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    exact Or.inr ⟨i,mem_univ i,fits_of_contains M R _ j
      (fun x hx => List.mem_toFinset.mpr (hp x hx))⟩
  · rintro ⟨_,B,hd,h⟩
    exact test_of_check M R B univ (fun i _ k _ => hd i k) h

end UMP.Cover.Separate
