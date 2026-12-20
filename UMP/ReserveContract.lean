import UMP.CoverPartition

/-!
# Contracting the common labels of two independent selections
-/

namespace UMP.Reserve
open Finset Cover Module Submodule
variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n} {w : Selection n}

theorem contract (hw : Independent A w) :
    ∃ B : PairMatrix F r n, ∀ u, Disjoint u w →
      (Independent B u ↔ Independent A (u ∪ w)) := by
  let W := space A w
  obtain ⟨P,hP⟩ := W.exists_isCompl
  let π := P.projection W hP.symm
  let B : PairMatrix F r n := Matrix.of fun i j => π (fun k => A k j) i
  refine ⟨B,fun u hd => ?_⟩
  have hm : space B u = (space A u).map π := by
    change Submodule.span F (Set.range (π ∘ columns A u)) = _
    rw [space,Submodule.map_span,Set.range_comp]
  have hp : space B u ≤ P := by
    rw [hm]
    rintro _ ⟨x,_,rfl⟩
    exact projection_apply_mem hP.symm _
  have he : space B u ⊔ W = space A (u ∪ w) := by
    rw [space_union,hm]
    change (space A u).map π ⊔ W = space A u ⊔ W
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨x,hx,rfl⟩
      have eq : π x = x - W.projection P hP x :=
        eq_sub_of_add_eq (projection_add_projection_eq_self hP.symm x)
      rw [eq]
      exact Submodule.sub_mem _ (mem_sup_left hx) (mem_sup_right (projection_apply_mem hP _))
    · intro x hx
      exact mem_sup.mpr ⟨π x,⟨x,hx,rfl⟩,_,projection_apply_mem hP x,
        projection_add_projection_eq_self hP.symm x⟩
  have hz : space B u ⊓ W = ⊥ := disjoint_iff.mp (hP.symm.disjoint.mono_left hp)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (space B u) W
  rw [he,hz,finrank_bot,show finrank F W = _ from space_rank hw] at hr
  simp only [Independent,linearIndependent_iff_card_le_finrank_span,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,card_union_of_disjoint hd]
  change u.card*2 ≤ finrank F (space B u) ↔ (u.card+w.card)*2 ≤ finrank F (space A (u ∪ w))
  omega

theorem lift_gain {B : PairMatrix F r n} {u s : Selection n}
    (hb : ∀ t, Disjoint t w → (Independent B t ↔ Independent A (t ∪ w)))
    (hs : Disjoint s w) (hu : Disjoint u w) (hg : Gain B s u) :
    Gain A (s ∪ w) (u ∪ w) ∧ distance (s ∪ w) (u ∪ w) = distance s u := by
  refine ⟨⟨(hb u hu).mp hg.1,?_⟩,?_⟩
  · rw [card_union_of_disjoint hs,card_union_of_disjoint hu,hg.2]
    omega
  · have he {b c : Selection n} (h : Disjoint b w) : (b ∪ w) \ (c ∪ w) = b \ c := by
      ext i
      have hn : i ∈ b → i ∉ w := fun hi => disjoint_left.mp h hi
      simp only [mem_sdiff,mem_union]; tauto
    rw [distance,he hs,he hu]
    rfl

end UMP.Reserve
