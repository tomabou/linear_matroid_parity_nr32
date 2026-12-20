import UMP.HIShellLinkCofactor

/-! # Orienting each cut by its signed excess -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def face (b : Bool) (M : Matrix I I F) := if b then M else M.transpose

def order (b : Bool) (σ : Equiv.Perm I) := if b then σ else σ.symm

def axis {V : Type} (b : Bool) (u v : I → V) := if b then u else v

def slots {V : Type} [DecidableEq V] (H : Finset V) (u : I → V) : Finset I :=
  univ.filter fun i => u i ∈ H

def offered {V : Type} [DecidableEq V] (H : Finset V) (u : I → V) (good : V → Prop)
    [DecidablePred good] := (slots H u).filter fun i => good (u i)

theorem face_det (b : Bool) (M : Matrix I I F) : (face b M).det = M.det := by
  cases b <;> simp [face]

omit [Fintype I] [DecidableEq I] in
theorem face_nz (b : Bool) (m : ∀ i, M (σ i) i ≠ 0) :
    ∀ i, face b M (order b σ i) i ≠ 0 := by
  cases b
  · intro i
    simpa [face,order] using m (σ.symm i)
  · exact m

variable {V : Type} [DecidableEq V] {H : Finset V}
    {u v : I → V} {b : Bool} {good : V → Prop} [DecidablePred good]

omit [DecidableEq I] in
theorem orient {q : I}
    (rest : ∀ k, k ≠ q → (u (σ k) ∈ H ↔ v k ∈ H))
    (arrow : if b then u (σ q) ∈ H ∧ v q ∉ H ∧ good (u (σ q))
      else v q ∈ H ∧ u (σ q) ∉ H ∧ good (v q)) :
    ∃ j, Through (slots H (axis b u v)) (slots H (axis b v u))
      (offered H (axis b u v) good) (order b σ) j := by
  cases b
  · change v q ∈ H ∧ u (σ q) ∉ H ∧ good (v q) at arrow
    refine ⟨σ q,?_,?_,?_,?_⟩
    · simp [offered,slots,axis,order,arrow.1,arrow.2.2]
    · simp [slots,axis,order,arrow.1]
    · simp [slots,axis,arrow.2.1]
    · intro k ne
      have miss : σ.symm k ≠ q := fun e => ne ((σ.apply_symm_apply k).symm.trans (congrArg σ e))
      simpa [slots,axis,order] using (rest _ miss).symm
  · change u (σ q) ∈ H ∧ v q ∉ H ∧ good (u (σ q)) at arrow
    refine ⟨q,?_,?_,?_,?_⟩
    · simp [offered,slots,axis,order,arrow.1,arrow.2.2]
    · simp [slots,axis,order,arrow.1]
    · simp [slots,axis,arrow.2.1]
    · intro k ne
      simpa [slots,axis,order] using rest k ne

omit [DecidableEq I] in
theorem orient_exits
    (h : ∀ τ : Equiv.Perm I, (∀ i, M (τ i) i ≠ 0) →
      ∃ j, Through (slots H (axis b u v)) (slots H (axis b v u))
      (offered H (axis b u v) good) (order b τ) j) :
    Exits (face b M) (slots H (axis b u v)) (slots H (axis b v u))
      (offered H (axis b u v) good) := by
  intro τ nz
  have back := face_nz b nz
  have eq : face b (face b M) = M := by cases b <;> simp [face]
  rw [eq] at back
  simpa only [show order b (order b τ) = τ by cases b <;> rfl] using h _ back

end UMP.Shell.Contact
