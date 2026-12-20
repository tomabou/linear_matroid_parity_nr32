import UMP.Panels

/-!
# Four numerical blocks in an actual parity dictionary

The exchanged columns are placed first in each basis order.
The extra columns are all input columns, in their original order.
-/

namespace UMP.Panels

open Augment Dictionary
noncomputable section

variable {r n : ℕ} {F : Type} [Field F] {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

theorem after_order (h : Completed A s Z) (h' : Completed A t W)
    (hw : W ⊆ Z) (e : ↥(removed s t Z W) ≃ Fresh s t) :
    ∃ δ : Index s Z ≃ Index t W, ∀ i, h'.basis (δ i) = after h e i := by
  have hi : LinearIndependent F (after h e) := by
    rw [← chart_det_iff h.basis, minor_det]
    exact (minor_iff h e hw).mpr h'
  have hx (i : Index s Z) : ∃ j, augmentedColumns A t W j = after h e i := by
    change after h e i ∈ Set.range (augmentedColumns A t W)
    rw [← after_range h e hw]
    exact Set.mem_range_self _
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i j hij
    apply hi.injective
    rw [← hf, ← hf, hij]
  have hsurj : Function.Surjective f := by
    intro j
    have hy : augmentedColumns A t W j ∈ Set.range (after h e) := by
      rw [after_range h e hw]
      exact Set.mem_range_self _
    obtain ⟨i,hi⟩ := hy
    exact ⟨i, h'.1.injective ((hf i).trans hi)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, ?_⟩
  intro i
  rw [Completed.basis_apply]
  exact hf i

abbrev Kept (s t : Selection n) (Z W : Finset (Fin r)) :=
  { i : Index s Z // i ∉ removed s t Z W }

/-- Numerical update of the completed basis table and the removed columns.
The pivot is the exchange minor in the old dictionary. -/
theorem dictionary_update (h : Completed A s Z) (h' : Completed A t W)
    (hw : W ⊆ Z) (e : ↥(removed s t Z W) ≃ Fresh s t) :
    ∃ e' : (↥(removed s t Z W) ⊕ Kept s t Z W) ≃ Index t W,
      (∀ j, h'.basis (e' (.inl j)) = fun i => A i (name (e j))) ∧
      (∀ j, h'.basis (e' (.inr j)) = h.basis j.val) ∧
      coords h'.basis e' (Sum.elim
        (fun j : ↥(removed s t Z W) => h.basis j.val)
        (fun j i => A i j)) =
        pivot (minor h e) ((fundamental h).submatrix Subtype.val id)
          ((fundamental h).submatrix (fun j : Kept s t Z W => j.val) (name ∘ e))
          ((fundamental h).submatrix Subtype.val id) := by
  obtain ⟨δ, hδ⟩ := after_order h h' hw e
  let u := Equiv.sumCompl (fun i : Index s Z => i ∈ removed s t Z W)
  let e' := u.trans δ
  have hn (j : ↥(removed s t Z W)) :
      h'.basis (e' (.inl j)) = fun i => A i (name (e j)) :=
    (hδ j.val).trans (after_changed h e j)
  have ho (j : Kept s t Z W) : h'.basis (e' (.inr j)) = h.basis j.val :=
    (hδ j.val).trans ((after_kept h e j.property).trans (h.basis_apply _).symm)
  refine ⟨e',hn,ho,?_⟩
  exact coordinates_after h.basis h'.basis u e' (fun j i => A i j)
    (fun j i => A i (name (e j))) hn ho ((minor_iff h e hw).mpr h')

end
end UMP.Panels
