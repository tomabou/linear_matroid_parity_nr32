import UMP.HIOpenMinor
import UMP.HIPivotProofReduced

/-! # Exact rectangular coordinates after reversing all auxiliary pairs

The row and column sets may have different cardinalities. No gain or
cardinality assumption on the proposed selection is needed. -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel Dictionary Cover Layers Opening
variable {F : Type} [Field F] {n r N j k : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
    {M : Vertex n r (N+1) → Vertex n r (N+1) → F}
    {ps : List (Pivot (Vertex n r (N+1)))}

theorem Log.clean_band (log : Log (Set.range (embed n r (N+1))) M t ps)
    (bi : Bipartite (setup s ∅ N).base t.A) (v : UMP.Selection n)
    (Z : Finset (Fin r)) :
    (required t s v ∪ Z.image (unitRow n N)) \ (ps.map Pivot.row).toFinset =
      ends r N (s \ v) ∪ Z.image (unitRow n N) ∧
    incoming t s v \ (ps.map Pivot.col).toFinset = ends r N (v \ s) := by
  have nr (o : Origin n r) : embed n r (N+1) o ∉ (ps.map Pivot.row).toFinset := by
    intro h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact log.chain.separate.reserved _ hp (!p.tipRow) ⟨o,by simp [endpoint,e]⟩
  have nc (o : Origin n r) : embed n r (N+1) o ∉ (ps.map Pivot.col).toFinset := by
    intro h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact log.chain.separate.reserved _ hp p.tipRow ⟨o,by cases q : p.tipRow <;> simp [endpoint,q,e]⟩
  have clean {z} (m : z ∈ band t s v) :
      z ∈ ends r N (touched s v) ∨
      (z ∈ (ps.map Pivot.row).toFinset ∧ (setup s ∅ N).base z = true) ∨
      (z ∈ (ps.map Pivot.col).toFinset ∧ (setup s ∅ N).base z = false) := by
    rcases log.cover_band bi z m with a|⟨p,hp,⟨rfl,b⟩|⟨rfl,b⟩⟩
    · rcases mem_union.mp a with b|b
      · exact .inl b
      · obtain ⟨i,_,rfl⟩ := mem_image.mp b
        rcases mem_band.mp m with ⟨_,_,_,e⟩|d
        · cases e
        · exact (log.not_original (.inr i) d).elim
    · exact .inr (.inl ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩),b⟩)
    · exact .inr (.inr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩),b⟩)
  constructor
  · ext z
    rw [mem_sdiff,mem_union,mem_union]
    constructor
    · rintro ⟨m|m,no⟩
      · obtain ⟨hm,b⟩ := mem_filter.mp m
        rcases clean hm with a|a|a
        · left
          cases z with
          | inl p =>
            have pos : p.1 ∈ s := of_decide_eq_true b
            exact (ends_real p).mpr ((mem_union.mp ((ends_real p).mp a)).resolve_right
              (fun g => (mem_sdiff.mp g).2 pos))
          | inr z => exact (ends_other _ a).elim
        · exact (no a.1).elim
        · exact Bool.noConfusion (b.symm.trans a.2)
      · exact .inr m
    · rintro (m|m)
      · obtain ⟨p,h,rfl⟩ := mem_image.mp m
        have q := (mem_product.mp h).1
        exact ⟨.inl (mem_filter.mpr ⟨mem_union_left _ ((ends_real p).mpr (mem_union_left _ q)),
          decide_eq_true (mem_sdiff.mp q).1⟩),nr (.inl p)⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        exact ⟨.inr (mem_image_of_mem _ hi),nr (.inr i)⟩
  · ext z
    rw [mem_sdiff, incoming, mem_filter]
    constructor
    · rintro ⟨⟨m,b⟩,no⟩
      rcases clean m with a|a|a
      · cases z with
        | inl p =>
          have neg : p.1 ∉ s := of_decide_eq_false b
          exact (ends_real p).mpr ((mem_union.mp ((ends_real p).mp a)).resolve_left
            (fun g => neg (mem_sdiff.mp g).1))
        | inr z => exact (ends_other _ a).elim
      · exact Bool.noConfusion (b.symm.trans a.2)
      · exact (no a.1).elim
    · intro m
      obtain ⟨p,h,rfl⟩ := mem_image.mp m
      have q := (mem_product.mp h).1
      exact ⟨⟨mem_union_left _ ((ends_real p).mpr (mem_union_right _ q)),
        decide_eq_false (mem_sdiff.mp q).2⟩,nc (.inl p)⟩

end UMP.HI.Reverse
