import UMP.Panels
import UMP.AugmentSpan
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finding the panel columns by Gaussian elimination

The executable scan reads its input list from right to left.
A normalized pivot is stored only for an accepted column.
The counter bounds input scalar reads, scalar zero tests, arithmetic and
inversions. It charges a whole row scan even if the first nonzero is early.
It is a scalar budget, separate from a simulation by machine instructions.
-/

namespace UMP.Panels.Gaussian
open Module Matrix Submodule Augment

variable {F I : Type} {p : ℕ}

/-- Materialize a vector before further references to its coordinates. -/
def store (x : Fin p → F) : Fin p → F :=
  let a := Vector.ofFn x
  a.get

@[simp] theorem store_eq (x : Fin p → F) : store x = x := by
  funext i
  simp [store, Vector.get]
  rfl

abbrev Pivot (p : ℕ) (F : Type) := Fin p × (Fin p → F)

structure State (p : ℕ) (I F : Type) where
  pivots : List (Pivot p F)
  chosen : Finset I
  work : ℕ

variable [Field F]

def reduce : List (Pivot p F) → (Fin p → F) → (Fin p → F)
  | [], x => x
  | (i,v) :: ps, x =>
    let y := reduce ps x
    let c := y i
    store (y - c • v)

def reduction (ps : List (Pivot p F)) : (Fin p → F) →ₗ[F] (Fin p → F) where
  toFun := reduce ps
  map_add' := by
    intro x y
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      rcases a with ⟨i,v⟩
      simp only [reduce, store_eq, ih, Pi.add_apply, add_smul]
      abel
  map_smul' := by
    intro a x
    induction ps with
    | nil => rfl
    | cons d ps ih =>
      rcases d with ⟨i,v⟩
      simp only [reduce, store_eq, ih, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_sub, mul_smul]

@[simp] theorem reduction_apply (ps : List (Pivot p F)) (x : Fin p → F) :
    reduction ps x = reduce ps x := rfl

variable [DecidableEq I] [DecidableEq F]

def accept (s : State p I F) (j : I) (i : Fin p) (y : Fin p → F) : State p I F :=
  let a := (y i)⁻¹
  ⟨(i,store (a • y)) :: s.pivots, insert j s.chosen,
    s.work + (2*p*s.pivots.length + 2*p) + (p+1)⟩

def push (A : Matrix (Fin p) I F) (j : I) (s : State p I F) : State p I F :=
  let y := reduce s.pivots (store (A.col j))
  match (List.finRange p).find? (fun i => y i != 0) with
  | none => { s with work := s.work + (2*p*s.pivots.length + 2*p) }
  | some i => accept s j i y

def scan (A : Matrix (Fin p) I F) : List I → State p I F
  | [] => ⟨[],∅,0⟩
  | j :: js => push A j (scan A js)

structure Valid (A : Matrix (Fin p) I F) (js : List I) (s : State p I F) : Prop where
  count : s.pivots.length = s.chosen.card
  subset : ∀ j ∈ s.chosen, j ∈ js
  indep : LinearIndepOn F A.col s.chosen
  zero : ∀ j ∈ js, reduce s.pivots (A.col j) = 0
  diff : ∀ x, x - reduce s.pivots x ∈ span F (A.col '' s.chosen)
  cost : s.work ≤ js.length * (2*p*p + 3*p + 1)

variable {A : Matrix (Fin p) I F} {js : List I} {s : State p I F}

omit [DecidableEq I] [DecidableEq F] in
theorem Valid.width (h : Valid A js s) : s.pivots.length ≤ p := by
  rw [h.count, ← span_card h.indep]
  simpa only [finrank_pi, Fintype.card_fin] using (span F (A.col '' s.chosen)).finrank_le

omit [DecidableEq I] [DecidableEq F] in
theorem Valid.budget (h : Valid A js s) (j : I) :
    s.work + (2*p*s.pivots.length + 2*p) + (p+1) ≤
      (j :: js).length * (2*p*p + 3*p + 1) := by
  have hl := Nat.mul_le_mul_left (2*p) h.width
  rw [List.length_cons, Nat.succ_mul js.length]
  have := h.cost
  omega

omit [DecidableEq I] [DecidableEq F] in
theorem Valid.kernel (h : Valid A js s) :
    span F (A.col '' s.chosen) ≤ LinearMap.ker (reduction s.pivots) := by
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact LinearMap.mem_ker.mpr (h.zero _ (h.subset j hj))

omit [DecidableEq F] in
theorem Valid.accepted (h : Valid A js s) (j : I) (i : Fin p)
    (hi : reduce s.pivots (A.col j) i ≠ 0) :
    Valid A (j :: js) (accept s j i (reduce s.pivots (A.col j))) := by
  let y := reduce s.pivots (A.col j)
  have hne : A.col j ∉ span F (A.col '' s.chosen) := by
    intro hj
    exact hi (congrFun (LinearMap.mem_ker.mp (h.kernel hj)) i)
  have hn : j ∉ s.chosen :=
    fun hj => hne (subset_span ⟨j,hj,rfl⟩)
  let S := span F (A.col '' (↑(insert j s.chosen) : Set I))
  have hle : span F (A.col '' s.chosen) ≤ S :=
    span_mono (Set.image_mono (Finset.subset_insert _ _))
  have hy : y ∈ S := by
    have hj : A.col j ∈ S := subset_span ⟨j,Finset.mem_insert_self _ _,rfl⟩
    simpa only [sub_sub_cancel] using S.sub_mem hj (hle (h.diff (A.col j)))
  refine ⟨?_,?_,?_,?_,?_,h.budget j⟩
  · simp [accept, h.count, hn]
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.subset k hk)
  · simp only [accept, Finset.coe_insert]
    exact h.indep.insert hne
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · simp only [accept, reduce, store_eq, smul_smul, mul_inv_cancel₀ hi, one_smul, sub_self]
    · simp [accept, reduce, h.zero _ hk]
  · intro x
    simp only [accept, reduce, store_eq, sub_sub_eq_add_sub, add_sub_right_comm]
    exact S.add_mem (hle (h.diff x)) (S.smul_mem _ (S.smul_mem _ hy))

theorem Valid.pushed (h : Valid A js s) (j : I) :
    Valid A (j :: js) (push A j s) := by
  simp only [push, store_eq]
  split
  · next he =>
      have hz : reduce s.pivots (A.col j) = 0 := by
        funext i
        simpa using List.find?_eq_none.mp he i (List.mem_finRange i)
      refine ⟨h.count,fun k hk => List.mem_cons_of_mem _ (h.subset k hk),h.indep,?_,h.diff,
        le_trans (Nat.le_add_right _ _) (h.budget j)⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact hz
      · exact h.zero _ hk
  · next i he =>
      exact h.accepted j i (by simpa using List.find?_some he)

theorem scan_valid (A : Matrix (Fin p) I F) (js : List I) :
    Valid A js (scan A js) := by
  induction js with
  | nil =>
    refine ⟨rfl,by simp [scan],?_,by simp,?_,by simp [scan]⟩
    · simp [scan]
    · intro x
      simp [scan, reduce]
  | cons j js ih => exact ih.pushed j

omit [DecidableEq I] [DecidableEq F] in
theorem Valid.full (h : Valid A js s) (hj : ∀ j, j ∈ js) :
    span F (A.col '' s.chosen) = span F (Set.range A.col) := by
  apply le_antisymm (span_mono (Set.image_subset_range _ _))
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  change A.col j ∈ span F (A.col '' s.chosen)
  simpa only [h.zero _ (hj j), sub_zero] using h.diff (A.col j)

variable [Fintype I]

/-- For any full row rank input and any column order covering all
columns, the computed set has size p and forms a nonsingular minor. -/
theorem scan_spec (hA : LinearIndependent F A.row) (hj : ∀ j, j ∈ js) :
    (scan A js).work ≤ js.length * (2*p*p + 3*p + 1) ∧
    (scan A js).chosen.card = p ∧
    ∀ e : Fin p ≃ ↥(scan A js).chosen, (A.submatrix id (Subtype.val ∘ e)).det ≠ 0 := by
  have h := scan_valid A js
  refine ⟨h.cost,?_,?_⟩
  · rw [← span_card h.indep, h.full hj, ← rank_eq_finrank_span_cols,
      rank_eq_finrank_span_row, finrank_span_eq_card hA, Fintype.card_fin]
  · intro e
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_cols_iff_isUnit]
    exact h.indep.linearIndependent_restrict.comp e e.injective

end UMP.Panels.Gaussian
