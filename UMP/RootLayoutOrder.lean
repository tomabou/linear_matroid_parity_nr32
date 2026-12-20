import UMP.RootLayout

/-! # Simultaneously ordering the two incidences of every record

Counting at height b suffices. Below the middle a contributing record
has precisely one endpoint there, and at the middle it has two. Sort
records, not endpoints, so that the two occurrences agree on the ID.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum

variable {I F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n} {start : I → ℕ}
    {a : ℕ} [Field F] {D : Matrix (Cell L m r) (Cell L m r) F}

theorem depth_range (cap : ∀ i, start i + L i ≤ 2*a+1) (p : Index L m) :
    1 ≤ depth start a p ∧ depth start a p ≤ a+1 := by
  have := grades cap p
  unfold depth
  omega

abbrev Slice (start : I → ℕ) (q : Batch a → Index L m) (b : ℕ) :=
  {i : Batch a // depth start a (q i) = b+1}

theorem slice_card (cap : ∀ i, start i + L i ≤ 2*a+1)
    (tight : Complementary (2*a+1) (height start (2*a+1)) D)
    (q : Batch a → Index L m) (src : Fin 2 → Fin r)
    (nz : (D.submatrix (choose q src) (choose q src)).det ≠ 0)
    (b : ℕ) (hb : b ≤ a) :
    Fintype.card (Slice start q b) = if b = a then 1 else 2 := by
  let x (i : Batch a) : Cell L m r := inl (q i)
  let y (i : Batch a) : Cell L m r := inr (inl (q i))
  let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  let u (i : Bool) : Cell L m r := inr (inr (src (e i)))
  let f := Sum.elim x (Sum.elim y u)
  have test : (D.submatrix f f).det ≠ 0 := by
    let k := (Equiv.refl (Batch a)).sumCongr ((Equiv.refl (Batch a)).sumCongr e)
    have ef : f = choose q src ∘ k := by
      funext z
      rcases z with i|(i|j) <;> rfl
    rw [ef,← submatrix_submatrix,det_submatrix_equiv_self]
    exact nz
  let h := height (L := L) (m := m) (r := r) start (2*a+1)
  have pair (i : Batch a) : h (x i) + h (y i) = 2*a+1+1 :=
    (grades cap (q i)).2.2.2.2
  have zero (l : Bool) : h (u l) = 0 := rfl
  have eq := tight.two x y u pair zero test (b+1) (by omega)
  change (∑ z, if h (Sum.elim x (Sum.elim y u) z) = b+1 then 1 else 0) = 2 at eq
  have id' (i : Batch a) :
      (if h (x i) = b+1 then 1 else 0) + (if h (y i) = b+1 then 1 else 0) =
        if depth start a (q i) = b+1 then (if b=a then 2 else 1) else 0 := by
    have := pair i
    change _ = if min (h (x i)) (h (y i)) = b+1 then _ else _
    split_ifs <;> omega
  rw [Fintype.sum_sum_type] at eq
  conv_lhs at eq => rhs; rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero,
    Nat.zero_ne_add_one,ite_false,sum_const_zero,add_zero,← sum_add_distrib] at eq
  have eq := (sum_congr (s₁ := univ) rfl (fun i _ => id' i)).symm.trans eq
  rw [← sum_filter,sum_const,smul_eq_mul] at eq
  rw [Fintype.card_subtype]
  split at eq <;> split <;> omega

def level : Batch a → ℕ
  | inl _ => a+1
  | inr v => v.1.val+1

/-- A single permutation of physical record occurrences. -/
theorem depth_order (cap : ∀ i, start i + L i ≤ 2*a+1)
    (tight : Complementary (2*a+1) (height start (2*a+1)) D)
    (q : Batch a → Index L m) (src : Fin 2 → Fin r)
    (nz : (D.submatrix (choose q src) (choose q src)).det ≠ 0) :
    ∃ e : Equiv.Perm (Batch a), ∀ z, depth start a (q (e z)) = level z := by
  have counts := slice_card cap tight q src nz
  let c : Slice start q a ≃ Fin 1 := Fintype.equivFinOfCardEq (by simp [counts])
  let d (j : Fin a) : Slice start q j.val ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [counts _ j.isLt.le,ite_eq_right j.isLt.ne])
  let f : Batch a → Batch a := Sum.elim (fun _ => (c.symm 0).val)
    (fun p => ((d p.1).symm p.2).val)
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨lo,hi⟩ := depth_range cap (q z)
    by_cases h : depth start a (q z) = a+1
    · let i : Slice start q a := ⟨z,h⟩
      use inl ()
      change (c.symm 0).val = i.val
      rw [show (0 : Fin 1) = c i from Subsingleton.elim _ _,c.symm_apply_apply]
    · let j : Fin a := ⟨depth start a (q z)-1,by omega⟩
      let i : Slice start q j.val := ⟨z,by dsimp [j];omega⟩
      use inr (j,d j i)
      change ((d j).symm (d j i)).val = i.val
      rw [Equiv.symm_apply_apply]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩),?_⟩
  rintro (z|⟨j,u⟩)
  · exact (c.symm 0).property
  · exact ((d j).symm u).property

end UMP.HI.Face.Stair.Layout
