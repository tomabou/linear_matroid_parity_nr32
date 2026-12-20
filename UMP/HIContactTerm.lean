import UMP.FrozenDet

/-!
# Reading a determinant term from a directed contact matching

The matching is on the vertex names, including surviving auxiliary names.
The row and column enumerations can be arbitrary.
-/

namespace UMP.Frozen.Selection
open Finset

variable {V ι F : Type*} [Fintype ι] [DecidableEq V] {L : Selection V ι}
  {M : Finset (V × V)}

private theorem counts (h : Matches L.vertices M) (z : V) :
    ((M.filter fun e => z = e.1).card : ℤ) + (M.filter fun e => z = e.2).card =
      hit L.vertices z := by
  simpa only [degree, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    using h z

theorem perm_of_matching {base : V → Bool} (h : Matches L.vertices M)
    (cols : ∀ i, base (L.col i) = false)
    (bi : ∀ e ∈ M, base e.1 = true ∧ base e.2 = false) :
    ∃ σ : Equiv.Perm ι, L.edges σ = M := by
  have row_mem (e : V × V) (he : e ∈ M) : ∃ i, L.row i = e.1 := by
    have a := counts h e.1
    have b : 0 < (M.filter fun u => e.1 = u.1).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
    have c : e.1 ∈ L.vertices := by
      by_contra hn
      simp only [hit, hn, ↓reduceIte] at a
      omega
    rcases mem_union.mp c with c | c
    · obtain ⟨i, _, hi⟩ := mem_image.mp c
      exact ⟨i, hi⟩
    · obtain ⟨i, _, hi⟩ := mem_image.mp c
      have d := (bi e he).1
      rw [← hi, cols] at d
      contradiction
  have col_edge (i : ι) : ∃ j, (L.row j, L.col i) ∈ M := by
    have a := counts h (L.col i)
    have b : L.col i ∈ L.vertices := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have c : (M.filter fun e => L.col i = e.1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hm, eq⟩ := mem_filter.mp he
      have d := (bi e hm).1
      rw [← eq, cols] at d
      contradiction
    simp only [hit, b, ↓reduceIte, c, card_empty] at a
    obtain ⟨e, he⟩ := card_pos.mp
      (show 0 < (M.filter fun u => L.col i = u.2).card by omega)
    obtain ⟨hm, eq⟩ := mem_filter.mp he
    obtain ⟨j, hj⟩ := row_mem e hm
    exact ⟨j, by rw [hj, eq]; exact hm⟩
  have same_row (e d : V × V) (he : e ∈ M) (hd : d ∈ M) (ed : e.1 = d.1) : e = d := by
    have a := counts h e.1
    have b : (M.filter fun u => e.1 = u.1).card ≤ 1 := by
      unfold hit at a
      split at a <;> omega
    exact card_le_one.mp b e (mem_filter.mpr ⟨he, rfl⟩) d (mem_filter.mpr ⟨hd, ed⟩)
  choose f hf using col_edge
  have inj : Function.Injective f := by
    intro i j eq
    exact L.col_injective (congrArg Prod.snd
      (same_row _ _ (hf i) (hf j) (congrArg L.row eq)))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hf i
  · intro e he
    obtain ⟨i, eq⟩ := row_mem e he
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact mem_image.mpr ⟨j, mem_univ _, same_row _ _ (hf j) he eq⟩

variable [DecidableEq ι] [Field F] {A : V → V → F}

omit [DecidableEq V] in
theorem term_of_entries {σ : Equiv.Perm ι}
    (h : ∀ i, A (L.row (σ i)) (L.col i) ≠ 0) : L.term A σ ≠ 0 := by
  apply mul_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => h i)
  exact (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign σ)).ne_zero

theorem term_of_matching {base : V → Bool} (h : Matches L.vertices M)
    (cols : ∀ i, base (L.col i) = false)
    (bi : ∀ a b, A a b ≠ 0 → base a = true ∧ base b = false)
    (nz : ∀ e ∈ M, A e.1 e.2 ≠ 0) :
    ∃ σ : Equiv.Perm ι, L.edges σ = M ∧ L.term A σ ≠ 0 := by
  obtain ⟨σ, rfl⟩ := perm_of_matching h cols fun e he => bi _ _ (nz e he)
  exact ⟨σ, rfl, term_of_entries fun i => nz (L.edge σ i) (mem_image_of_mem _ (mem_univ i))⟩

end UMP.Frozen.Selection
