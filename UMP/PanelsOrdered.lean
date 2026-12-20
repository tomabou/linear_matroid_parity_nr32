import UMP.PanelsExecBatch

/-!
# Canonical row order after executable restoration

The row names distinguish original input columns from identity singletons.
The output label of a pivot replaces the old name in its physical row.
-/

namespace UMP.Panels.Exec

open Matrix Augment Dictionary
variable {r n : ℕ} {F : Type} {s t : Selection n} {Z W : Finset (Fin r)}

abbrev Name (r n : ℕ) := (Fin n × Bool) ⊕ Fin r

def label : Index s Z → Name r n
  | .inl p => .inl (p.1.val,p.2)
  | .inr z => .inr z.val

theorem label_injective : Function.Injective (@label r n s Z) := by
  rintro (⟨⟨i,hi⟩,b⟩ | ⟨z,hz⟩) (⟨⟨j,hj⟩,c⟩ | ⟨w,hw⟩) <;> simp [label]

def current (src : Index s Z → Option (Fin n × Bool)) (i : Index s Z) : Name r n :=
  match src i with
  | none => label i
  | some j => .inl j

def locate (src : Index s Z → Option (Fin n × Bool)) (k : Index t W) :=
  (rows s ∅ Z ∅).find? (fun i => decide (current src i = label k))

theorem locate_spec {src : Index s Z → Option (Fin n × Bool)}
    (δ : Index s Z ≃ Index t W) (h : ∀ i, current src i = label (δ i))
    (k : Index t W) : locate src k = some (δ.symm k) := by
  unfold locate
  cases he : (rows s ∅ Z ∅).find? (fun i => decide (current src i = label k)) with
  | none =>
    have hi : δ.symm k ∈ rows s ∅ Z ∅ := by
      rw [mem_rows]
      cases δ.symm k <;> simp
    have hf := List.find?_eq_none.mp he (δ.symm k) hi
    simp [h] at hf
  | some i =>
    have hi : label (δ i) = label k := by
      simpa only [h,decide_eq_true_eq] using List.find?_some he
    exact congrArg some (δ.eq_symm_apply.mpr (label_injective hi))

variable [Field F] [DecidableEq F] {A : PairMatrix F r n}

def restoreOrdered (s t : Selection n) (Z W : Finset (Fin r))
    (M : Matrix (Index s Z) (Fin n × Bool) F) :
    Matrix (Index t W) (Fin n × Bool) F :=
  match restoreBatched (r.sqrt + 1) s t Z W M with
  | none => 0
  | some (N,src) => Matrix.of fun k j =>
    match locate src k with
    | none => 0
    | some i => N i j

theorem restoreOrdered_spec (h : Completed A s Z) (h' : Completed A t W)
    (hw : W ⊆ Z) :
    restoreOrdered s t Z W (fundamental h) = fundamental h' := by
  obtain ⟨δ,src,hr,hn,ho⟩ := restoreBatched_spec h h' hw (Nat.succ_pos r.sqrt)
  have hl (i) : current src i = label (δ i) := by
    by_cases hi : i ∈ removed s t Z W
    · obtain ⟨j,hj,hs,hd⟩ := hn i hi
      let a : Index t W := .inl (⟨j.1,(Finset.mem_sdiff.mp hj).1⟩,j.2)
      have he : δ i = a := h'.basis.injective (hd.trans (h'.basis_apply a).symm)
      rw [current,hs,he]
      rfl
    · obtain ⟨hs,hd⟩ := ho i hi
      rw [current,hs]
      cases i with
      | inl p =>
        have hp : p.1.val ∈ t := by simpa using hi
        let a : Index t W := .inl (⟨p.1.val,hp⟩,p.2)
        have he : δ (.inl p) = a := h'.basis.injective
          (hd.trans ((h.basis_apply _).trans (h'.basis_apply a).symm))
        rw [he]; rfl
      | inr z =>
        have hz : z.val ∈ W := by simpa using hi
        let a : Index t W := .inr ⟨z.val,hz⟩
        have he : δ (.inr z) = a := h'.basis.injective
          (hd.trans ((h.basis_apply _).trans (h'.basis_apply a).symm))
        rw [he]; rfl
  ext k j
  simp [restoreOrdered,hr,locate_spec δ hl]

end UMP.Panels.Exec
