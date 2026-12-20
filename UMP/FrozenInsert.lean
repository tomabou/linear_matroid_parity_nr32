import UMP.FrozenPivot

/-!
# One dummy insertion in the HI blossom update

The rectangular chart uses separate row and column types. The Boolean labels
describe the union of old blocks being merged. The tilt of the update depends
on the side occupied by the tip *after* pivoting. The new row and column
are both named by none. All identities hold over an arbitrary field.
-/

namespace UMP.Frozen

structure Insertion (R C : Type*) where
  row : R
  col : C
  inRow : R → Bool
  inCol : C → Bool
  tipRow : Bool

namespace Insertion

variable {R C F : Type*} [Field F] (p : Insertion R C) (A : R → C → F)

/-- The chosen edge runs from the outside predecessor to a retiring
endpoint in the block. -/
structure Valid : Prop where
  rowSide : p.inRow p.row = !p.tipRow
  colSide : p.inCol p.col = p.tipRow
  nz : A p.row p.col ≠ 0

def copiedColumn (i : R) : F :=
  if p.inRow i = !p.tipRow then A i p.col else 0

def copiedRow (j : C) : F :=
  if p.inCol j = p.tipRow then A p.row j else 0

/-- Copy a restricted row and column and exchange the new pair. -/
def insert : Option R → Option C → F
  | none, none => (A p.row p.col)⁻¹
  | none, some j => (A p.row p.col)⁻¹ * p.copiedRow A j
  | some i, none => -(p.copiedColumn A i * (A p.row p.col)⁻¹)
  | some i, some j =>
      A i j - p.copiedColumn A i * (A p.row p.col)⁻¹ * p.copiedRow A j

theorem diagonal (h : p.Valid A) : p.insert A none none ≠ 0 := inv_ne_zero h.nz

theorem reverse_entry (h : p.Valid A) (i : R) (j : C) :
    p.insert A (some i) (some j) -
      p.insert A (some i) none * (p.insert A none none)⁻¹ *
        p.insert A none (some j) = A i j := by
  simp only [insert, inv_inv, neg_mul, mul_assoc, mul_inv_cancel_left₀ h.nz, sub_neg_eq_add]
  exact sub_add_cancel _ _

theorem changed {i : R} {j : C} (hne : p.insert A (some i) (some j) ≠ A i j) :
    p.inRow i = !p.tipRow ∧ p.inCol j = p.tipRow ∧ A i p.col ≠ 0 ∧ A p.row j ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra he <;>
    apply hne <;> simp [insert, copiedColumn, copiedRow, he]

theorem same_side {i : R} {j : C} (hs : p.inRow i = p.inCol j) :
    p.insert A (some i) (some j) = A i j := by
  by_contra bad
  obtain ⟨a,b,_⟩ := p.changed A bad
  rw [a,b] at hs
  cases p.tipRow <;> simp_all

theorem new_edge {i : R} {j : C} (old : A i j = 0)
    (new : p.insert A (some i) (some j) ≠ 0) :
    p.inRow i = !p.tipRow ∧ p.inCol j = p.tipRow ∧ A i p.col ≠ 0 ∧ A p.row j ≠ 0 :=
  p.changed A (by rwa [old])

theorem contact_row (h : p.Valid A) (j : C) :
    p.insert A none (some j) ≠ 0 ↔ p.inCol j = p.tipRow ∧ A p.row j ≠ 0 := by
  by_cases hj : p.inCol j = p.tipRow <;> simp [insert,copiedRow,hj,h.nz]

theorem contact_col (h : p.Valid A) (i : R) :
    p.insert A (some i) none ≠ 0 ↔ p.inRow i = !p.tipRow ∧ A i p.col ≠ 0 := by
  by_cases hi : p.inRow i = !p.tipRow <;> simp [insert,copiedColumn,hi,h.nz]

theorem retire_col (h : p.Valid A) (ht : p.tipRow = true) {i : R}
    (out : p.inRow i = false) : p.insert A (some i) (some p.col) = 0 := by
  simp [insert,copiedRow,copiedColumn,h.colSide,ht,out,mul_assoc,inv_mul_cancel₀ h.nz]

theorem retire_row (h : p.Valid A) (ht : p.tipRow = false) {j : C}
    (out : p.inCol j = false) : p.insert A (some p.row) (some j) = 0 := by
  simp [insert,copiedRow,copiedColumn,h.rowSide,ht,out,mul_inv_cancel₀ h.nz]

/-- A row with no contact across the merger boundary retains every old
entry and has zero contact with the newly added column. -/
theorem protected_row (h : p.Valid A) {i : R}
    (quiet : ∀ j, p.inRow i ≠ p.inCol j → A i j = 0) :
    p.insert A (some i) none = 0 ∧ ∀ j, p.insert A (some i) (some j) = A i j := by
  have hx : p.copiedColumn A i = 0 := by
    unfold copiedColumn
    split
    · rename_i hi
      exact quiet _ (by rw [hi,h.colSide]; simp)
    · rfl
  simp [insert,hx]

theorem protected_col (h : p.Valid A) {j : C}
    (quiet : ∀ i, p.inRow i ≠ p.inCol j → A i j = 0) :
    p.insert A none (some j) = 0 ∧ ∀ i, p.insert A (some i) (some j) = A i j := by
  have hy : p.copiedRow A j = 0 := by
    unfold copiedRow
    split
    · rename_i hj
      exact quiet _ (by rw [hj,h.rowSide]; simp)
    · rfl
  simp [insert,hy]

def chart : (Option R ⊕ Option C) → (Option R ⊕ Option C) → F
  | .inl x, .inr y => p.insert A x y
  | _, _ => 0

def index : Pivot (Option R ⊕ Option C) := ⟨.inl none, .inr none, p.tipRow⟩

variable {n : ℕ}

def extendedMinor (u : Fin n → R) (v : Fin n → C) :=
  Pivot.block (p.chart A) [p.index] (fun i => .inl (some (u i))) (fun j => .inr (some (v j)))

theorem det_restore (h : p.Valid A) (u : Fin n → R) (v : Fin n → C) :
    (p.extendedMinor A u v).det =
      (A p.row p.col)⁻¹ * (Matrix.of fun i j => A (u i) (v j)).det := by
  have hn : p.chart A p.index.row p.index.col ≠ 0 := p.diagonal A h
  unfold extendedMinor
  rw [Pivot.det_cons hn]
  congr 2
  ext i j
  exact p.reverse_entry A h (u i) (v j)

theorem nonsingular_iff (h : p.Valid A) (u : Fin n → R) (v : Fin n → C) :
    (p.extendedMinor A u v).det ≠ 0 ↔ (Matrix.of fun i j => A (u i) (v j)).det ≠ 0 := by
  rw [p.det_restore A h]
  simp [h.nz]

end Insertion
end UMP.Frozen
