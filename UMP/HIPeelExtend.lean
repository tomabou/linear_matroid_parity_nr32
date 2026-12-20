import UMP.HIPeelScan

/-! # Extending a prescribed set of rows to a nonsingular square minor -/

namespace UMP.HI.Peel
open Finset Matrix
variable {V F ι : Type} [DecidableEq V] [Field F] {B : V → V → F}
    {R C S : Finset V}

open Module Submodule Augment

def cut (B : V → V → F) (R C : Finset V) : Matrix ↥R ↥C F :=
  Matrix.of fun i j => B i j

theorem free_cols : Free B R C ↔ LinearIndependent F (cut B R C).col := by
  rw [free_iff (Subtype.val : ↥R → V) (by ext x; simp)]
  rfl

theorem free_rank : Free B R C ↔ (cut B R C).rank = C.card := by
  rw [free_cols,linearIndependent_iff_card_eq_finrank_span,
    rank_eq_finrank_span_cols,Fintype.card_coe,eq_comm]
  rfl

theorem free_swap (size : R.card = C.card) :
    Free B R C ↔ Free (fun x y => B y x) C R := by
  rw [free_rank,free_rank]
  change _ ↔ (cut B R C)ᵀ.rank = R.card
  rw [rank_transpose,size]

omit [DecidableEq V] in
theorem Free.rows (h : Free B R C) (sub : R ⊆ S) : Free B S C :=
  fun f z => h f (fun x hx => z x (sub hx))

theorem extend_rows [Fintype V] (sub : R ⊆ S) :
    (∃ E, R ⊆ E ∧ E ⊆ S ∧ E.card = C.card ∧ Free B E C) ↔
      Free (fun x y => B y x) C R ∧ Free B S C := by
  constructor
  · rintro ⟨E,h,g,size,free⟩
    exact ⟨((free_swap size).mp free).subset h,free.rows g⟩
  · rintro ⟨rows,cols⟩
    rw [free_iff (Subtype.val : ↥C → V) (by ext x; simp)] at rows
    obtain ⟨E,left,right,ind,spanE⟩ := extend_finset rows sub
    have size : E.card = C.card := by
      rw [← span_card ind,spanE,← Set.range_domRestrict]
      change finrank F (span F (Set.range (cut B S C).row)) = _
      rw [← rank_eq_finrank_span_row]
      exact free_rank.mp cols
    refine ⟨E,left,right,size,(free_swap size).mpr ?_⟩
    rw [free_iff (Subtype.val : ↥C → V) (by ext x; simp)]
    exact ind

end UMP.HI.Peel
