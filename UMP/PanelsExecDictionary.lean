import UMP.PanelsExec

/-!
# Running restoration on the actual input dictionary

The row list and column list are enumerated deterministically from their
labels. A returned source on an exchanged row names the new input column.
-/

namespace UMP.Panels.Exec
open Module Matrix Augment Dictionary

variable {r n : ℕ} {F : Type} [Field F] {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

def rows (s t : Selection n) (Z W : Finset (Fin r)) : List (Index s Z) :=
  let a := s.attach.sort (· ≤ ·) ×ˢ [false,true]
  let b := Z.attach.sort (· ≤ ·)
  (a.map Sum.inl ++ b.map Sum.inr).filter (fun i => decide (i ∈ removed s t Z W))

def cols (s t : Selection n) : List (Fin n × Bool) :=
  (t \ s).sort (· ≤ ·) ×ˢ [false,true]

theorem rows_nodup (s t : Selection n) (Z W : Finset (Fin r)) :
    (rows s t Z W).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.append
  · exact ((Finset.sort_nodup _ _).product (by decide : [false,true].Nodup)).map
      Sum.inl_injective
  · exact (Finset.sort_nodup _ _).map Sum.inr_injective
  · rw [List.disjoint_left]
    rintro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp

@[simp] theorem mem_rows (i : Index s Z) :
    i ∈ rows s t Z W ↔ i ∈ removed s t Z W := by
  cases i with
  | inl p => rcases p with ⟨x,b⟩; cases b <;> simp [rows]
  | inr z => simp [rows]

@[simp] theorem mem_cols (j : Fin n × Bool) :
    j ∈ cols s t ↔ j.1 ∈ t \ s := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [cols]

theorem target_eq (h : Completed A s Z) (h' : Completed A t W) (hw : W ⊆ Z) :
    target h.basis (fun j i => A i j) (rows s t Z W) (cols s t) =
      Set.range h'.basis := by
  let e := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr h'.2)
  have he : Set.range (after h e) = Set.range h'.basis := by
    rw [after_range h e hw]
    exact congrArg Set.range (funext h'.basis_apply).symm
  rw [← he]
  apply Set.Subset.antisymm
  · rintro _ (⟨i,hi,rfl⟩|⟨⟨j,b⟩,hj,rfl⟩)
    · have hn : i ∉ removed s t Z W := fun hm => hi ((mem_rows i).mpr hm)
      exact ⟨i,(after_kept h e hn).trans (h.basis_apply i).symm⟩
    · let q : Fresh s t := (⟨j,(mem_cols _).mp hj⟩,b)
      refine ⟨(e.symm q).val,?_⟩
      rw [after_changed, Equiv.apply_symm_apply]
      rfl
  · rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ removed s t Z W
    · let q := e ⟨i,hi⟩
      exact Or.inr ⟨name q,(mem_cols _).mpr q.1.property,(after_changed h e ⟨i,hi⟩).symm⟩
    · exact Or.inl ⟨i,fun hm => hi ((mem_rows i).mp hm),
        (h.basis_apply _).trans (after_kept h e hi).symm⟩

variable [DecidableEq F]

def restoreTable (s t : Selection n) (Z W : Finset (Fin r))
    (M : Matrix (Index s Z) (Fin n × Bool) F) :=
  run (cols s t) (rows s t Z W) M

theorem restoreTable_spec (h : Completed A s Z) (h' : Completed A t W) (hw : W ⊆ Z) :
    ∃ (δ : Index s Z ≃ Index t W) (src : Index s Z → Option (Fin n × Bool)),
      restoreTable s t Z W (fundamental h) =
        some ((fundamental h').submatrix δ id,src) ∧
      (∀ i ∈ removed s t Z W, ∃ j : Fin n × Bool,
        j.1 ∈ t \ s ∧ src i = some j ∧ h'.basis (δ i) = fun x => A x j) ∧
      (∀ i ∉ removed s t Z W, src i = none ∧ h'.basis (δ i) = h.basis i) := by
  obtain ⟨D,src,hr,ha,hb⟩ :=
    run_spec h.basis (fun j x => A x j) (rows s t Z W) (cols s t)
      (rows_nodup _ _ _ _) (by rw [target_eq h h' hw]; exact h'.basis.span_eq)
  have hx (i : Index s Z) : ∃ j, h'.basis j = D i := by
    change D i ∈ Set.range h'.basis
    rw [← target_eq h h' hw]
    by_cases hi : i ∈ rows s t Z W
    · obtain ⟨j,hj,_,hd⟩ := ha i hi
      exact Or.inr ⟨j,hj,hd.symm⟩
    · exact Or.inl ⟨i,hi,(hb i hi).2.symm⟩
  choose f hf using hx
  have hf' : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨?_,Fintype.card_congr (D.indexEquiv h'.basis)⟩
    intro i j he
    apply D.injective
    rw [← hf,← hf,he]
  let δ := Equiv.ofBijective f hf'
  have hδ (i) : h'.basis (δ i) = D i := hf i
  refine ⟨δ,src,?_,?_,?_⟩
  · have hd : D = h'.basis.reindex δ.symm :=
      DFunLike.ext _ _ fun i => (hδ i).symm.trans (h'.basis.reindex_apply δ.symm i).symm
    have ht : coords D id (fun j x => A x j) = (fundamental h').submatrix δ id := by
      rw [hd]
      ext i j
      simp [coords, fundamental, Basis.repr_reindex, Finsupp.equivMapDomain_apply]
    rw [← ht]
    exact hr
  · intro i hi
    rw [hδ]
    obtain ⟨j,hj,hs,hd⟩ := ha i ((mem_rows _).mpr hi)
    exact ⟨j,(mem_cols _).mp hj,hs,hd⟩
  · intro i hi
    rw [hδ]
    exact hb i (fun hm => hi ((mem_rows _).mp hm))

end UMP.Panels.Exec
