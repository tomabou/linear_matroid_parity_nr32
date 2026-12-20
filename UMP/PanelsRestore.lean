import UMP.PanelsDictionary
import UMP.PanelsRun

/-!
# Restoration of the target parity dictionary in boundedly many panels
-/

namespace UMP.Panels

open Module Augment Dictionary
noncomputable section
variable {r n : ℕ} {F : Type} [Field F] {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

/-- Every legal completed exchange has an exact numerical restoration
with panel width b. The last basis and its table agree with the requested
target up to the same row permutation. -/
theorem dictionary_restore (h : Completed A s Z) (h' : Completed A t W)
    (hw : W ⊆ Z) {b : ℕ} (hb : 0 < b) :
    ∃ (m : ℕ) (D : Basis (Index s Z) F (Fin r → F)) (δ : Index s Z ≃ Index t W),
      m ≤ ((removed s t Z W).card + b - 1) / b ∧
      Run b h.basis D m ∧
      (∀ i, D i = h'.basis (δ i)) ∧
      coords D id (fun j i => A i j) = (fundamental h').submatrix δ id := by
  let e := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr h'.2)
  let rows := Equiv.sumCompl (fun i : Index s Z => i ∈ removed s t Z W)
  obtain ⟨m,D,σ,hm,hr,hn,ho⟩ :=
    restore h.basis rows (fun j i => A i (name (e j))) ((minor_iff h e hw).mpr h') hb
  obtain ⟨δ,hδ⟩ := after_order h h' hw (σ.trans e)
  have hd (i : Index s Z) : D i = h'.basis (δ i) := by
    rw [hδ]
    by_cases hi : i ∈ removed s t Z W
    · exact (hn ⟨i,hi⟩).trans (after_changed h (σ.trans e) ⟨i,hi⟩).symm
    · exact (ho ⟨i,hi⟩).trans ((h.basis_apply i).trans (after_kept h _ hi).symm)
  refine ⟨m,D,δ,?_,hr,hd,?_⟩
  · simpa only [Fintype.card_coe] using hm
  · have he : D = h'.basis.reindex δ.symm :=
      DFunLike.ext _ _ fun i => (hd i).trans (h'.basis.reindex_apply δ.symm i).symm
    rw [he]
    ext i j
    simp [coords, fundamental, Basis.repr_reindex, Finsupp.equivMapDomain_apply]

end
end UMP.Panels
