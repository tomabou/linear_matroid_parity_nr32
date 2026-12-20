import UMP.HIReducedFrameSurface
import UMP.HIReducedTipSurface

/-! # Projected signed cofactors for the actual rectangular exchange

The outer pairing uses the single unmasked tight table from the hit.
Every positive cut is still tested on the original endpoints. Visibility
is applied only to the full internal cofactor columns.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

open UMP.Shell.Border Face.Stair.Direct
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {l : List (Gate (Node n r N))}

theorem Ordered.prune_cross (ord : Ordered s Z t j v l)
    (dif : ∀ g ∈ l, x ∈ g.H → y ∉ g.H) :
    masked s Z t j ps v x y =
      if Cuts.mark l true x && Cuts.mark l false y then tightTable s Z t j ps x y else 0 := by
  have eq : (∀ H ∈ cuts s Z t j, (gate s Z t j v H).permit x y) ↔
      ∀ g ∈ l, g.permit x y := by
    refine ⟨?_,fun yes H m => yes _ ((ord.2.2 _).mpr ⟨_,m,rfl⟩)⟩
    intro yes g m
    obtain ⟨H,mH,rfl⟩ := (ord.2.2 _).mp m
    exact yes H mH
  have yes : (∀ H ∈ cuts s Z t j, (gate s Z t j v H).permit x y) ↔
      (Cuts.mark l true x && Cuts.mark l false y) = true := by
    simp only [eq,Cuts.permit_iff dif,Bool.and_eq_true,Cuts.mark_true]
  unfold masked
  split <;> rename_i b
  · rw [ite_eq_left (yes.mp b)]
  · rw [ite_eq_right (mt yes.mpr b)]

def rawRect (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Matrix.of fun i q => tightTable s Z t j ps
    (rowName s Z t j ps v W i) (colName s Z t j ps v q)

theorem Contacts.exterior (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (W : Finset (Fin r)) :
    Layout.Exterior (outerGate s Z t j v) (endpoints s Z t j ps v W)
      Layout.dir l (visible s Z t j) (skew (rect s Z t j ps v W)) (skew (rawRect s Z t j ps v W)) := by
  refine ⟨c.src.disjoint v,ord.cover,?_,?_,?_,?_,?_⟩
  · intro x y nz
    cases x <;> cases y <;> simp [skew,Layout.dir] at nz ⊢
  · intro x y
    cases x <;> cases y <;> simp [skew]
  · intro x y nz i hx hy
    apply c.visible_of_cross i hx hy
    cases x <;> cases y <;> simp [skew] at nz
    · exact .inl nz
    · exact .inr nz
  · intro x y z
    cases x <;> cases y <;> simp [skew,rawRect,rect] at z ⊢ <;> simp [masked,z]
  · rintro (x|x) (y|y) dif
    · simp [skew]
    · simp only [Layout.dir,endpoints,Sum.elim_inl,Sum.elim_inr,skew,Matrix.fromBlocks_apply₁₂,
        rect,rawRect,Matrix.of_apply] at dif ⊢
      exact ord.prune_cross dif
    · simp only [Layout.dir,endpoints,Sum.elim_inl,Sum.elim_inr,skew,Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply,Matrix.transpose_apply,rect,rawRect,Matrix.of_apply] at dif ⊢
      have rev : ∀ g ∈ l, rowName s Z t j ps v W y ∈ g.H →
          colName s Z t j ps v x ∉ g.H := fun g m a b => dif g m b a
      rw [ord.prune_cross rev,Bool.and_comm]
      have negated (b : Bool) (z : F) : -(if b then z else 0) = if b then -z else 0 := by
        cases b <;> simp
      exact negated _ _
    · simp [skew]

noncomputable def rootMatrix (l : List (Gate (Node n r N))) (bal : FitsOuter s Z t j ps v W) :=
  surface (Layout.inner bal (skew (rect s Z t j ps v W)))
    (Layout.retain bal l (visible s Z t j))
    ((skew (rawRect s Z t j ps v W)).submatrix (Layout.left bal) (Layout.left bal))

theorem Contacts.project (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (bal : FitsOuter s Z t j ps v W) : border bal = rootMatrix l bal :=
  (c.exterior ord W).surface_eq bal

theorem Contacts.root_test (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1)) :
    PivotOK h v W ↔ ∃ bal : FitsOuter s Z t j ps v W, (rootMatrix l bal).det ≠ 0 := by
  rw [c.src.border_iff sub size dist]
  apply exists_congr
  intro bal
  rw [c.project ord]

end UMP.HI.PhaseLink.Reduced
