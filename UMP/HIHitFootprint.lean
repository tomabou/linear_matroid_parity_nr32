import UMP.HIHitSingleton

/-! # Exact support on the final numerical table, including all inserted pairs -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen
variable {ps : List (Pivot (Vertex n r (N+1)))} {Z : Finset (Fin r)}

def footprint (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :=
  (t.path x ++ t.path y).toFinset ∪ t.dummy.biUnion (fun e => {e.1,e.2})

omit [Field F] [DecidableEq F] in
theorem mem_footprint (v : Vertex n r (N+1)) :
    v ∈ footprint t x y ↔ v ∈ t.path x ++ t.path y ∨ OnDummy t v := by
  simp only [footprint,mem_union,List.mem_toFinset,mem_biUnion,mem_insert,
    mem_singleton,OnDummy]

theorem hit_footprint (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (log : Log (Set.range (embed n r (N+1))) (chartAt A s N) t ps)
    (e : ↥(removed s (s ∆ UMP.Reserve.names (t.path x ++ t.path y))
      (Blocks.active A s) (Blocks.active A s \ spent (t.path x ++ t.path y))) ≃
        Fresh s (s ∆ UMP.Reserve.names (t.path x ++ t.path y))) :
    (place (log.chain.separate.names embed_injective) (Dictionary.view e (side ps))).vertices =
      footprint t x y := by
  let E := embed n r (N+1)
  let p := t.path x ++ t.path y
  let L := Dictionary.view e (side ps)
  have real (i : Fin n) (b : Bool) :
      Sum.inl (i,b) ∈ L.vertices ↔ Sum.inl (i,b) ∈ p := by
    obtain ⟨nd,_,bal⟩ := hit_paths hs bound hit
    rw [mem_view_real,← (paired_of_balance nd bal).names]
    unfold touched
    rw [← Finset.symmDiff_def,symmDiff_symmDiff_cancel_left]
  have root (i : Fin r) :
      Sum.inr (Sum.inl i) ∈ L.vertices ↔ Sum.inr (Sum.inl i) ∈ p := by
    have sub := (hit_spent hs bound hit).1
    rw [mem_view_single,Finset.sdiff_sdiff_eq_self sub]
    simp [spent,p]
  rw [place_vertices]
  ext v
  rw [mem_footprint,onDummy_iff E log.stored,mem_image]
  constructor
  · rintro ⟨(⟨i,b⟩|z|⟨i,b⟩),mem,rfl⟩
    · exact .inl ((real i b).mp mem)
    · exact .inl ((root z).mp mem)
    · exact .inr ⟨i,b,rfl⟩
  · rintro (mem|⟨i,b,eq⟩)
    · rcases v with ⟨i,b⟩|z|u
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
        obtain ⟨i,b,eq⟩ := (onDummy_iff E log.stored _).mp d
        exact ⟨_,mem_view_dummy e _ i b,eq⟩
    · exact ⟨_,mem_view_dummy e _ i b,eq⟩

end UMP.HI.Reverse
