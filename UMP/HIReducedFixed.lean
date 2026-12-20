import UMP.HIReducedFrameAll

/-! # Scatter the projected cofactor columns to one physical coordinate space

Both the dimension and the raw alternating form on the ambient coordinates
are independent of the proposed exchange and the released singleton set.
-/
namespace UMP.HI.PhaseLink.Reduced
open Matrix Sum UMP.Shell.Border UMP.Shell.Contact
open Face.Stair.Direct

namespace Layout
variable {T V J F U : Type} [Fintype T] [DecidableEq T] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Field F] [Fintype U] [DecidableEq U]
    (G : J → Gate V) (name : T → V) (side : T → Bool)
    (a : T → U) (l : List (Gate V)) (showAt : V → Bool)
    (M : Matrix T T F)

noncomputable def place : Matrix U (Rows (Small G name side) (Ext G name)) F :=
  Matrix.of fun u x => match entry G name side x with
  | none => 0
  | some z => if u = a z then 1 else 0

noncomputable def columns :=
  place G name side a * display (localBlock G name side M)
    (keepAt G name side l showAt) (Ext G name)

omit [DecidableEq T] [Fintype J] [DecidableEq J] in
theorem placed (X : Matrix U U F) :
    localOuter G name side (X.submatrix a a) =
      (place G name side a)ᵀ * X * place G name side a := by
  ext i j
  simp only [localOuter,of_apply,Matrix.mul_apply,transpose_apply,place]
  cases entry G name side i <;> cases entry G name side j <;> simp

theorem scatter (X : Matrix U U F) :
    localMatrix G name side l showAt M (X.submatrix a a) =
      (columns G name side a l showAt M)ᵀ * X * columns G name side a l showAt M := by
  unfold localMatrix surface columns
  rw [placed,transpose_mul]
  simp only [Matrix.mul_assoc]

end Layout

open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {h : Completed A s Z}

def fixedForm (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  skew (Matrix.of (tightTable s Z t j ps))

def addresses (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Sum.map (rowName s Z t j ps v W) (colName s Z t j ps v)

noncomputable def fixedColumns (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N)))
    (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Layout.columns (outerGate s Z t j v) (endpoints s Z t j ps v W) Layout.dir
    (addresses s Z t j ps v W) (cutOrder s Z t j v) (visible s Z t j)
    (skew (rect s Z t j ps v W))

theorem boundary_fixed (v : UMP.Selection n) (W : Finset (Fin r)) :
    boundary s Z t j ps v W =
      (fixedColumns s Z t j ps v W)ᵀ * fixedForm s Z t j ps * fixedColumns s Z t j ps v W := by
  have eq : skew (rawRect s Z t j ps v W) = (fixedForm s Z t j ps).submatrix
      (addresses s Z t j ps v W) (addresses s Z t j ps v W) := by
    ext i l
    cases i <;> cases l <;> rfl
  unfold boundary
  rw [eq,Layout.scatter]
  rfl

theorem Contacts.fixed (c : Contacts h t j ps)
    (a : ℕ) (W : Finset (Fin r)) (sub : W ⊆ Z) (size : (Z \ W).card = 2*a)
    (Q : UMP.Selection n) (cnt : Q.card = a*(2*j+1)) :
    let U := fixedColumns s Z t j ps (s ∆ Q) W
    PivotOK h (s ∆ Q) W ↔ (Uᵀ * fixedForm s Z t j ps * U).det ≠ 0 := by
  intro U
  rw [c.reads a W sub size Q cnt,boundary_fixed]

end UMP.HI.PhaseLink.Reduced
