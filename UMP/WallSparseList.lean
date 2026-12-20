import UMP.WallBandsColumns

/-! # Readback with repeated, agreeing writes

The same physical address may be reached through several descriptors.
Repeated writes agree even when their positions in the list differ. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands.Store

variable {F : Type} [Zero F] {v : ℕ} {z : F} {r : ℕ}

private theorem agree (xs : List (ℕ × F)) (m : UnitColumn F)
    (safe : ∀ p ∈ xs, p.1 = r → p.2 = z)
    (full : (m[r]?).getD 0 = z ∨ (r,z) ∈ xs) :
    ((m.insertMany xs)[r]?).getD 0 = z := by
  induction xs generalizing m with
  | nil => simpa using full
  | cons p xs ih =>
    rw [UnitColumn.insertMany_cons]
    refine ih _ (fun q mq => safe q (List.mem_cons_of_mem _ mq)) ?_
    by_cases e : p.1 = r
    · exact Or.inl (by simp [e,safe p (by simp) e])
    · rw [UnitColumn.getElem?_insert]
      have ne : (r,z) ≠ p := by rintro rfl; exact e rfl
      simpa [e,ne] using full

theorem read_agree {xs : List (Store v F)} {a : Fin v}
    (safe : ∀ w ∈ xs, w.col = a → w.row = r → w.value = z)
    (full : z ≠ 0 → (⟨a,r,z⟩ : Store v F) ∈ xs) :
    ((pack xs a)[r]?).getD 0 = z := by
  rw [pack_eq,column,UnitColumn.ofList_eq_insertMany_empty]
  apply agree
  · intro p mp
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mp
    obtain ⟨m,h⟩ := List.mem_filter.mp mw
    exact safe w m (Fin.ext (beq_iff_eq.mp h))
  · by_cases h : z = 0
    · exact Or.inl (by simp [h])
    · exact Or.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨full h,by simp⟩,rfl⟩)

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands.Store

namespace UMP.HI.PhaseLink.Reduced.Static.Join
variable {I L : Type} [DecidableEq L]

/-- Keep a real row at every distinct label, never a linear combination. -/
def distinctBy (f : I → L) : List I → List I
  | [] => []
  | u::us =>
    let ys := distinctBy f us
    if f u ∈ ys.map f then ys else u::ys

theorem distinctBy_spec (f : I → L) (us : List I) :
    (∀ u ∈ distinctBy f us, u ∈ us) ∧
    ((distinctBy f us).map f).Nodup ∧
    (∀ u ∈ us, ∃ w ∈ distinctBy f us, f w = f u) := by
  induction us with
  | nil => simp [distinctBy]
  | cons u us ih =>
    obtain ⟨sub,nd,all⟩ := ih
    rw [distinctBy]
    split
    · next m =>
      refine ⟨fun v mv => List.mem_cons_of_mem _ (sub _ mv),nd,?_⟩
      intro v mv
      rcases List.mem_cons.mp mv with rfl|q
      · exact List.mem_map.mp m
      · exact all v q
    · next m =>
      refine ⟨?_,by simp only [List.map_cons,List.nodup_cons]; exact ⟨m,nd⟩,?_⟩
      · intro v mv
        exact List.mem_cons.mpr ((List.mem_cons.mp mv).imp_right (sub v))
      · intro v mv
        rcases List.mem_cons.mp mv with rfl|q
        · exact ⟨v,by simp,rfl⟩
        · obtain ⟨w,mw,eq⟩ := all v q
          exact ⟨w,List.mem_cons_of_mem _ mw,eq⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
