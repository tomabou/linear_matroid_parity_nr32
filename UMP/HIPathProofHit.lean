import UMP.HIPathProofCover

/-! # The actual search hit admits a matching of nonzero entries -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
open Frozen

theorem hit_path_cover (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    HasCover t.A (t.path x ++ t.path y).toFinset := by
  have nd := (hit_paths hs bound hit).1
  have full : (t.path x ++ (t.path y).reverse).Nodup := by
    obtain ⟨a,b,d⟩ := List.nodup_append.mp nd
    exact List.nodup_append.mpr ⟨a,by simpa using b,
      fun i hi l hl => d i hi l (List.mem_reverse.mp hl)⟩
  simpa using path_cover (hit_coupled hs bound hit) full

theorem hit_matches (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ M : Finset (Vertex n r (N+1) × Vertex n r (N+1)),
      Frozen.Matches (footprint t x y) M ∧ ∀ e ∈ M, t.A e.1 e.2 ≠ 0 := by
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have d := outer_data hs bound hit
  have part (p : Pivot (Vertex n r (N+1))) (m : p ∈ ps) :
      tip p ∈ (t.path x ++ t.path y).toFinset ↔ bud p ∈ (t.path x ++ t.path y).toFinset := by
    have e : (tip p,bud p) ∈ t.dummy := by
      rw [log.stored]
      exact mem_pairs.mpr ⟨_,m,names_pair _⟩
    simp only [List.mem_toFinset,List.mem_append]
    exact or_congr (hit_dummy_path hs bound hit d.lx e).2
      (hit_dummy_path hs bound hit d.ly e).2
  obtain ⟨W,⟨M,c,edges⟩,eq⟩ := (hit_path_cover hs bound hit).extend d.core.bi
    log.chain.separate.apart (fun _ m => diagonal_of_reverse log.built.reverse m) part
  have same : footprint t x y = W := by
    ext z
    rw [mem_footprint,eq,List.mem_toFinset]
    apply or_congr_right
    constructor
    · rintro ⟨e,m,h⟩
      rw [log.stored] at m
      obtain ⟨p,mp,he⟩ := mem_pairs.mp m
      rw [names_pair] at he
      subst e
      exact ⟨_,mp,h⟩
    · rintro ⟨p,m,h⟩
      exact ⟨(tip p,bud p),log.stored.symm ▸ mem_pairs.mpr ⟨_,m,names_pair _⟩,h⟩
  rw [same]
  exact ⟨M,c,fun e h => (edges _ h).1⟩

end UMP.HI.Reverse
