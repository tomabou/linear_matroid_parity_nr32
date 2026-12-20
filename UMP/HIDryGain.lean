import UMP.HIDryMinor

/-! # Recovering a gain on paths untouched by the inserted pairs -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Augment

theorem clean_completed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (no : ∀ z ∈ t.path x ++ t.path y, ¬ OnDummy t z) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) := by
  let c := setup s (Blocks.active A s) N
  let u := project s t x y
  let R := Blocks.active A s \ spent (t.path x ++ t.path y)
  have log := Log.start (O := Set.range (embed n r (N+1))) c (chartAt A s N)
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
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have b := chart_sides (t := c.start (chartAt A s N)) hr start.bi he e
  let p := t.path x ++ t.path y
  let L := Dictionary.view e (side ([] : List (Pivot (Vertex n r (N+1)))))
  have real (i : Fin n) (b : Bool) :
      Sum.inl (i,b) ∈ L.vertices ↔ Sum.inl (i,b) ∈ p := by
    obtain ⟨nd,_,bal⟩ := hit_paths hs bound hit
    rw [mem_view_real,← (paired_of_balance nd bal).names]
    unfold touched u project
    rw [← Finset.symmDiff_def,symmDiff_symmDiff_cancel_left]
  have root (i : Fin r) :
      Sum.inr (Sum.inl i) ∈ L.vertices ↔ Sum.inr (Sum.inl i) ∈ p := by
    have sub := (hit_spent hs bound hit).1
    rw [mem_view_single,Finset.sdiff_sdiff_eq_self sub]
    simp [spent,p]
  apply (hr.exchange_iff e sub).mp
  apply (clean_data hs bound hit no).minor (place he L) _ b.2
  intro v
  rw [place_vertices,mem_image,zone,← List.mem_append]
  constructor
  · rintro ⟨(⟨i,b⟩|z|⟨i,b⟩),mem,rfl⟩
    · exact (real i b).mp mem
    · exact (root z).mp mem
    · exact Fin.elim0 i
  · intro mem
    rcases v with ⟨i,b⟩|z|u
    · exact ⟨.inl (i,b),(real i b).mpr mem,rfl⟩
    · exact ⟨.inr (.inl z),(root z).mpr mem,rfl⟩
    · have ctx := (hit_data hs bound hit).1
      obtain ⟨_,tr⟩ := ctx.1.2.2.2
      have census := (setup_bank bound).census tr
      have vis := (ctx.2.2.1.tracked.table.paths x).add
        (ctx.2.2.1.tracked.table.paths y) _ mem
      have used : t.known (.inr (.inr u)) = true := by
        rcases vis with h|l
        · exact h
        · by_contra! h
          have := census.1 _ l (by simpa using h)
          simp [setup] at this
      have d := (census.2 _ used).resolve_left (by simp [setup])
      exact (no _ mem d).elim

theorem clean_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (no : ∀ z ∈ t.path x ++ t.path y, ¬ OnDummy t z) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (clean_completed hs bound hit no).independent))

end UMP.HI.Reverse
