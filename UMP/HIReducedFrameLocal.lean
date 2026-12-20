import UMP.HIReducedFrameSurface

/-!
# A total, shell-by-shell prescription

Only a failing group receives the fallback zero vector. The test is
local to that group. Exterior identity columns are present in all cases.
-/

namespace UMP.HI.PhaseLink.Reduced.Layout
open UMP.Shell.Contact UMP.Shell.Border Finset Sum Matrix

variable {T V J F : Type} [Fintype T] [DecidableEq T] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Field F]
    (G : J → Gate V) (name : T → V) (side : T → Bool)

abbrev Fits (i : J) :=
  Fintype.card (Large G name side i) = Fintype.card (Small G name side i) + 1

noncomputable def coordinate (i : J) (k : Option (Small G name side i)) : Option T :=
  if h : Fits G name side i then
    some ((Fintype.equivOfCardEq (α := Option (Small G name side i))
      (β := Large G name side i) (by rw [Fintype.card_option,h])) k).val
  else none

noncomputable def entry : Rows (Small G name side) (Ext G name) → Option T :=
  Sum.elim (fun p => coordinate G name side p.1 p.2) (fun e => some e.val)

noncomputable def localBlock (M : Matrix T T F) (i : J) :
    Matrix (Option (Small G name side i)) (Small G name side i) F :=
  Matrix.of fun x y =>
    match coordinate G name side i x with
    | none => 0
    | some z => M z y.val

noncomputable def keepAt (l : List (Gate V)) (showAt : V → Bool)
    (i : J) (k : Option (Small G name side i)) : Bool :=
  match coordinate G name side i k with
  | none => false
  | some z => Cuts.mark l (side z) (name z) && showAt (name z)

noncomputable def localOuter (A : Matrix T T F) :
    Matrix (Rows (Small G name side) (Ext G name)) (Rows (Small G name side) (Ext G name)) F :=
  Matrix.of fun x y =>
    match entry G name side x, entry G name side y with
    | some u, some v => A u v
    | _, _ => 0

noncomputable def localMatrix (l : List (Gate V)) (showAt : V → Bool)
    (M A : Matrix T T F) :=
  surface (localBlock G name side M) (keepAt G name side l showAt) (localOuter G name side A)

variable {G name side} (l : List (Gate V)) (showAt : V → Bool) (M A : Matrix T T F)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem coord_ok (h : Balance G name side) (i) (k) :
    coordinate G name side i k = some (expand h i k).val := by
  unfold coordinate
  rw [dite_eq_left (h i)]
  rfl

theorem local_ok (h : Balance G name side) :
    localMatrix G name side l showAt M A =
      surface (inner h M) (retain h l showAt) (A.submatrix (left h) (left h)) := by
  have internal : localBlock G name side M = inner h M := by
    funext i
    ext k z
    simp only [localBlock,of_apply,coord_ok h]
    rfl
  have keep : keepAt G name side l showAt = retain h l showAt := by
    funext i k
    simp only [keepAt,coord_ok h]
    rfl
  have good (x) : entry G name side x = some (left h x) := by
    rcases x with p|e
    · exact coord_ok h _ _
    · rfl
  have outer : localOuter G name side A = A.submatrix (left h) (left h) := by
    ext x y
    simp only [localOuter,of_apply,good,submatrix_apply]
  rw [localMatrix,internal,keep,outer]

omit [Fintype J] in
theorem zero_vector (i : J) (bad : ¬Fits G name side i)
    (x : Rows (Small G name side) (Ext G name)) :
    display (localBlock G name side M) (keepAt G name side l showAt)
      (Ext G name) x (inl i) = 0 := by
  rcases x with ⟨j,k⟩|e
  · by_cases eq : j = i
    · subst j
      simp [display,visible,project,keepAt,coordinate,bad]
    · simp [display,eq]
  · simp [display]

theorem local_fits (nz : (localMatrix G name side l showAt M A).det ≠ 0) :
    Balance G name side := by
  intro i
  by_contra bad
  apply nz
  apply Matrix.det_eq_zero_of_column_eq_zero (inl i)
  intro x
  rw [localMatrix,surface,Matrix.mul_apply]
  exact sum_eq_zero fun y _ => by rw [zero_vector _ _ _ i bad,mul_zero]

end UMP.HI.PhaseLink.Reduced.Layout
