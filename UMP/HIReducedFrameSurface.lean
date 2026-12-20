import UMP.HIReducedFrameDirect
import UMP.ShellBorderSurface

/-! # Exterior projection without a global matching of rows to columns -/

namespace UMP.HI.PhaseLink.Reduced.Layout
open UMP.Shell.Contact UMP.Shell.Border Finset Sum Matrix Face.Stair.Direct

variable {T V J F : Type} [Fintype T] [DecidableEq T] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Field F]
    {G : J → Gate V} {name : T → V} {side : T → Bool}
    {l : List (Gate V)} {showAt : V → Bool}

noncomputable def retain (h : Balance G name side) (l : List (Gate V)) (showAt : V → Bool)
    (i : J) (k : Option (Small G name side i)) :=
  let z := (expand h i k).val
  Cuts.mark l (side z) (name z) && showAt (name z)

structure Exterior (G : J → Gate V) (name : T → V) (side : T → Bool)
    (l : List (Gate V)) (showAt : V → Bool) (M A : Matrix T T F) : Prop where
  sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H
  cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H
  sides : ∀ x y, A x y ≠ 0 → side x ≠ side y
  flip : ∀ x y, A x y = -A y x
  visible : ∀ x y, A x y ≠ 0 → ∀ i, name x ∈ (G i).H → name y ∉ (G i).H →
    showAt (name x) = true
  kept : ∀ x y, A x y = 0 → M x y = 0
  crosses : ∀ x y, (∀ g ∈ l, name x ∈ g.H → name y ∉ g.H) →
    M x y = if Cuts.mark l (side x) (name x) && Cuts.mark l (side y) (name y)
      then A x y else 0

variable {M A : Matrix T T F} (h : Balance G name side)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem left_side (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (x : Rows (Small G name side) (Ext G name)) (i : J)
    (hx : name (left h x) ∈ (G i).H) :
    side (left h x) = (G i).b := by
  rcases x with ⟨j,k⟩|e
  · have eq : i = j := of_not_not fun n =>
      disjoint_left.mp (sep i j n) hx (expand h j k).property.1
    subst j
    exact (expand h i k).property.2
  · exact (e.property i hx).elim

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem Exterior.separate (a : Exterior G name side l showAt M A)
    {x y : Rows (Small G name side) (Ext G name)}
    (nz : A (left h x) (left h y) ≠ 0) :
    ∀ i, name (left h x) ∈ (G i).H → name (left h y) ∉ (G i).H :=
  fun i p q => a.sides _ _ nz
    ((left_side h a.sep x i p).trans (left_side h a.sep y i q).symm)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem Exterior.marked (a : Exterior G name side l showAt M A)
    {x y : Rows (Small G name side) (Ext G name)}
    (nz : A (left h x) (left h y) ≠ 0) :
    permit (retain h l showAt) (Ext G name) x =
      Cuts.mark l (side (left h x)) (name (left h x)) := by
  rcases x with ⟨i,k⟩|e
  · have hi := (expand h i k).property.1
    have vis := a.visible _ _ nz i hi (a.separate h nz i hi)
    change showAt (name (expand h i k).val) = true at vis
    simp [permit,retain,vis,left]
  · symm
    apply (Cuts.mark_true _ _).mpr
    intro g m hin
    obtain ⟨i,sub⟩ := a.cover g m
    exact (e.property i (sub hin)).elim

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem Exterior.outer (a : Exterior G name side l showAt M A)
    (x y : Rows (Small G name side) (Ext G name)) :
    let p := permit (retain h l showAt) (Ext G name)
    M (left h x) (left h y) =
      if p x && p y then A (left h x) (left h y) else 0 := by
  intro p
  by_cases nz : A (left h x) (left h y) ≠ 0
  · have dif : ∀ g ∈ l, name (left h x) ∈ g.H → name (left h y) ∉ g.H := by
      intro g m h₁ h₂
      obtain ⟨i,sub⟩ := a.cover g m
      exact a.separate h nz i (sub h₁) (sub h₂)
    have ny : A (left h y) (left h x) ≠ 0 := by
      rw [a.flip]
      exact neg_ne_zero.mpr nz
    unfold p
    rw [a.crosses _ _ dif,a.marked h nz,a.marked h ny]
  · have z := not_ne_iff.mp nz
    simp [a.kept _ _ z,z]

theorem Exterior.surface_eq (a : Exterior G name side l showAt M A) :
    condensed h M = surface (inner h M) (retain h l showAt) (A.submatrix (left h) (left h)) := by
  unfold condensed surface
  rw [← expose_frame]
  ext s t
  simp only [mul_apply,transpose_apply,Finset.sum_mul,submatrix_apply]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [a.outer h]
  simp only [exposed,of_apply,project,col_apply,Bool.and_eq_true]
  split_ifs <;> simp_all

end UMP.HI.PhaseLink.Reduced.Layout
