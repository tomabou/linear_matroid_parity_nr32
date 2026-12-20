import UMP.HIInnerOrder

/-! # Contacts after undoing an initial segment of a reverse pivot list

Eliminating a pair zeros its entire row and column. Later Schur updates
retain these zeros. Conversely, the tip of each pending pair avoids the
current pivot, so its full incident vector stays unchanged, even when
other rows or columns cancel. -/
namespace UMP.HI.Reverse
open Frozen

variable {V F : Type} [Field F] {A : V → V → F} {base : V → Bool}
  {ps qs : List (Pivot V)} {p q : Pivot V}

private theorem undo_bipartite (bi : Bipartite base A) (p : Pivot V) :
    Bipartite base (p.eliminate A) := by
  intro x y h
  by_cases old : A x y = 0
  · have left : A x p.col ≠ 0 := by
      intro hz
      exact h (by simp [Pivot.eliminate,old,hz])
    have right : A p.row y ≠ 0 := by
      intro hz
      exact h (by simp [Pivot.eliminate,old,hz])
    exact ⟨(bi _ _ left).1,(bi _ _ right).2⟩
  · exact bi x y old

private theorem undo_tip (bi : Bipartite base A) (d : A q.row q.col ≠ 0)
    (avoid : q.Avoids A p) (y : V) :
    Adj (p.eliminate A) (tip q) y ↔ Adj A (tip q) y := by
  obtain ⟨row,col⟩ := bi _ _ d
  cases e : q.tipRow
  · rw [show tip q = q.col by simp [tip,e],(undo_bipartite bi p).col col,bi.col col]
    have zero : A p.row q.col = 0 := by simpa [Pivot.Avoids,e] using avoid
    simp [Pivot.eliminate,zero]
  · rw [show tip q = q.row by simp [tip,e],(undo_bipartite bi p).row row,bi.row row]
    have zero : A q.row p.col = 0 := by simpa [Pivot.Avoids,e] using avoid
    simp [Pivot.eliminate,zero]

private theorem undo_zero (d : A p.row p.col ≠ 0) (ps : List (Pivot V)) :
    ∀ y, Pivot.run (p.eliminate A) ps p.row y = 0 ∧
      Pivot.run (p.eliminate A) ps y p.col = 0 := by
  suffices ∀ B : V → V → F, (∀ y, B p.row y = 0 ∧ B y p.col = 0) →
      ∀ y, Pivot.run B ps p.row y = 0 ∧ Pivot.run B ps y p.col = 0 by
    apply this
    intro y
    constructor
    · rw [Pivot.eliminate,mul_inv_cancel₀ d,one_mul,sub_self]
    · rw [Pivot.eliminate,mul_assoc,inv_mul_cancel₀ d,mul_one,sub_self]
  induction ps with
  | nil => exact fun _ h => h
  | cons r rs ih =>
    intro B h
    apply ih (r.eliminate B)
    intro y
    simp [Pivot.eliminate,(h y).1,(h y).2,(h r.col).1,(h r.row).2]

theorem undo_contacts (bi : Bipartite base A) (rev : Pivot.Reverse A (ps ++ qs)) :
    let B := Pivot.run A ps
    Bipartite base B ∧ Pivot.Reverse B qs ∧
    (∀ q ∈ qs, ∀ y, Adj B (tip q) y ↔ Adj A (tip q) y) ∧
    (∀ q ∈ ps, ∀ y, ¬ Adj B (tip q) y) := by
  induction ps generalizing A with
  | nil => exact ⟨bi,rev,fun _ _ _ => Iff.rfl,by simp⟩
  | cons r rs ih =>
    change Pivot.Reverse A (r :: (rs ++ qs)) at rev
    obtain ⟨post,rest,same,gone⟩ :=
      ih (undo_bipartite bi r) (rev.2.2.transfer rev.2.1)
    refine ⟨post,rest,?_,?_⟩
    · intro q m y
      have mem : q ∈ rs ++ qs := List.mem_append_right rs m
      exact (same q m y).trans
        (undo_tip bi (diagonal_of_reverse rev.2.2 mem) (rev.2.1 q mem) y)
    · intro q m y
      rcases List.mem_cons.mp m with rfl|mr
      · obtain ⟨row,col⟩ := bi _ _ rev.1
        obtain ⟨zr,zc⟩ := undo_zero rev.1 rs y
        cases e : q.tipRow
        · rw [show tip q = q.col by simp [tip,e],Pivot.run,post.col col]
          exact fun ne => ne zc
        · rw [show tip q = q.row by simp [tip,e],Pivot.run,post.row row]
          exact fun ne => ne zr
      · exact gone q mr y

theorem undo_prefix (bi : Bipartite base A) (rev : Pivot.Reverse A (ps ++ p :: qs)) :
    let B := Pivot.run A ps
    Bipartite base B ∧ B p.row p.col ≠ 0 ∧
    (∀ y, Adj B (tip p) y → Adj A (tip p) y) ∧
    (∀ q ∈ ps, ∀ y, ¬ Adj B (tip q) y) ∧
    (∀ q ∈ qs, ¬ Adj B (tip q) (bud p)) := by
  obtain ⟨post,rest,same,gone⟩ := undo_contacts bi rev
  refine ⟨post,rest.1,fun y => (same p List.mem_cons_self y).mp,gone,?_⟩
  intro q m
  exact (avoids_endpoints post rest.1 (diagonal_of_reverse rest.2.2 m) (rest.2.1 q m)).2

end UMP.HI.Reverse
