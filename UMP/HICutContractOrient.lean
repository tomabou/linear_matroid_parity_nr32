import UMP.HIShellLinkSide

/-! # Padding and signed elimination without a nonzero reference term -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
  {M : Matrix I I F} {R C X : Finset I} {σ : Equiv.Perm I} {q : I}

omit [Fintype I] in
theorem Through.balance (a : Through R C X σ q) : R.card = C.card + 1 := by
  have e : R = (insert q C).image σ := by
    ext i
    obtain ⟨k,rfl⟩ := σ.surjective i
    by_cases kq : k = q
    · simp [kq,a.2.1]
    · simp [kq,a.2.2.2 k kq]
  rw [e,card_image_of_injective _ σ.injective,card_insert_of_notMem a.2.2.1]

omit [Fintype I] in
theorem through_of_inward_zero (bal : R.card = C.card + 1)
    (incl : ∀ j ∈ C, σ j ∈ R) : ∃ q, Through R C R σ q := by
  obtain ⟨x,⟨xr,miss⟩,uniq⟩ :=
    existsUnique_notMem_image_of_injOn_of_card_eq_add_one σ.injective.injOn incl bal
  obtain ⟨q,rfl⟩ := σ.surjective x
  refine ⟨q,xr,xr,fun h => miss (mem_image_of_mem σ h),fun j ne =>
    ⟨fun jr => ?_,incl j⟩⟩
  by_contra nc
  apply ne
  apply σ.injective
  apply uniq
  exact ⟨jr,by simpa using nc⟩

theorem padding_exists (bal : R.card = C.card + 1) :
    ∃ σ : Equiv.Perm I, ∃ q, Through R C R σ q := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  let e : ↥C ≃ ↥(R.erase p) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem hp,bal,Nat.add_sub_cancel])
  refine ⟨e.extendSubtype,through_of_inward_zero bal fun j hj => ?_⟩
  exact mem_of_mem_erase (e.extendSubtype_mem j hj)

theorem Exits.unbalanced (ex : Exits M R C X) (h : R.card ≠ C.card + 1) : M.det = 0 := by
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro ρ _
  by_cases nz : ∀ j, M (ρ j) j ≠ 0
  · obtain ⟨j,hj⟩ := ex ρ nz
    exact (h hj.balance).elim
  push Not at nz
  obtain ⟨j,hj⟩ := nz
  rw [prod_eq_zero (f := fun i => M (ρ i) i) (mem_univ j) hj,mul_zero]

theorem collapse_directed (a : Through R C R σ q)
    (dir : ∀ i j, M i j ≠ 0 → j ∈ C → i ∈ R) :
    M.det = (collapse M R C R σ (σ q)).det :=
  collapse_det (fun _ nz =>
    through_of_inward_zero a.balance (fun j => dir _ _ (nz j))) (Subset.refl _) a

/-- External probes cannot enter the cofactor, even through the padded slot. -/
theorem coefficient_local (a : Through R C R σ q) {N : Matrix I I F}
    (agree : ∀ i ∈ R, ∀ j ∈ C, M i j = N i j) (x : I) :
    coefficient (inside M R σ) (σ q) x = coefficient (inside N R σ) (σ q) x := by
  unfold coefficient
  congr 1
  ext i k
  by_cases slot : k = σ q
  · simp [slot]
  by_cases ri : i ∈ R
  · by_cases rk : k ∈ R
    · have ne : σ.symm k ≠ q := fun h => slot ((σ.apply_symm_apply k).symm.trans (congrArg σ h))
      have hc := (a.2.2.2 _ ne).mp (by simpa using rk)
      simp [inside,ri,rk,slot,agree _ ri _ hc]
    · simp [inside,rk,slot]
  · simp [inside,ri,slot]

/-- Every new entry is an internal padding contact, a linear combination from
the same side of a remaining cut, or an old entry. -/
theorem collapse_preserves (a : Through R C R σ q) (P : I → I → Prop)
    (pad : ∀ i ∈ R, ∀ j ∈ C, P i j)
    (move : ∀ i ∈ R, ∀ j, P i j → P (σ q) j)
    (old : ∀ i j, M i j ≠ 0 → P i j) :
    ∀ i j, collapse M R C R σ (σ q) i j ≠ 0 → P i j := by
  intro i j nz
  by_cases eq : i = σ q
  · subst i
    rw [collapse_apply] at nz
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero nz
    have r : k ∈ R := by
      by_contra h
      simp [terminal_apply,h] at hk
    apply move k r
    apply old
    intro h
    simp [entry,h] at hk
  by_cases c : j ∈ C
  · have e : i = σ j := by
      by_contra h
      simp [collapse,outside,c,eq,h] at nz
    have ne : j ≠ q := fun h => eq (e.trans (congrArg σ h))
    exact pad _ (e.symm ▸ (a.2.2.2 _ ne).mpr c) j c
  apply old
  intro h
  simp [collapse,outside,c,eq,h] at nz

end UMP.Shell.Contact
