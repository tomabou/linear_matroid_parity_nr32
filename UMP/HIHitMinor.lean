import UMP.HIHitFootprint

/-! # A square exchange test on the actual hit matrix -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Augment
variable {ps : List (Pivot (Vertex n r (N+1)))} {Z W : Finset (Fin r)}
  {v : UMP.Selection n}

omit [DecidableEq F] in
theorem chart_sides {h : Completed A s Z}
    (hr : Realizes h (side ps) (chart (embed n r (N+1)) ps t.A))
    (bi : Bipartite (setup s Z N).base t.A)
    (he : Function.Injective (names (embed n r (N+1)) ps))
    (e : ↥(removed s v Z W) ≃ Fresh s v) :
    let L := place he (Dictionary.view e (side ps))
    (∀ i, (setup s Z N).base (L.row i) = true) ∧
    (∀ i, (setup s Z N).base (L.col i) = false) := by
  let B := Dictionary.core (side ps) (chart (embed n r (N+1)) ps t.A)
  have nz : B.det ≠ 0 := hr.unit.ne_zero
  constructor
  · rintro (⟨(⟨⟨i,hi⟩,b⟩|l),_⟩|u)
    · exact decide_eq_true hi
    · rfl
    · by_contra bad
      apply nz
      apply Matrix.det_eq_zero_of_row_eq_zero u
      intro i
      by_contra nn
      exact bad (bi _ _ nn).1
  · rintro (i|u)
    · exact decide_eq_false (mem_sdiff.mp (e i).1.property).2
    · by_contra bad
      apply nz
      apply Matrix.det_eq_zero_of_column_eq_zero u
      intro i
      by_contra nn
      exact bad (bi _ _ nn).2

/-- All numeric entries in the minor are read from the table returned by
the search. Neither the extension nor an enumeration of the rows is input. -/
theorem hit_minor (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let u := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    let R := Blocks.active A s \ spent (t.path x ++ t.path y)
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (L : Frozen.Selection (Vertex n r (N+1)) ι),
      L.vertices = footprint t x y ∧ (∀ i, c.base (L.row i) = true) ∧
      (∀ i, c.base (L.col i) = false) ∧
      ((L.minor t.A).det ≠ 0 ↔ Completed A u R) := by
  intro c u R
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have init : Starts h (embed n r (N+1)) (chartAt A s N) := by
    rw [chartAt_eq h]
    exact starts_padded h
  have hr := log.chain.realizes init
  have sub : R ⊆ Blocks.active A s := sdiff_subset
  have dim : 2*u.card + R.card = r := by
    obtain ⟨ss,sz⟩ := hit_spent hs bound hit
    have size : u.card = s.card + 1 := (hit_shape hs bound hit).1
    have card : R.card = (Blocks.active A s).card - 2 := by
      unfold R
      rw [card_sdiff_of_subset ss,sz]
    have := card_le_card ss
    have := h.2
    omega
  let e := Fintype.equivOfCardEq ((dimensions (t := u) h sub).mpr dim)
  have he := log.chain.separate.names embed_injective
  have b := chart_sides hr (history_core _ (hit_data hs bound hit).1).bi he e
  exact ⟨_,_,_,place he (Dictionary.view e (side ps)),hit_footprint hs bound hit log e,
    b.1,b.2,hr.exchange_iff e sub⟩

end UMP.HI.Reverse
