import UMP.HIGradeOrder
import UMP.HIContactObstruction
import UMP.HIFreezeProofExposure

/-! # Root threshold in the actual graded table

All singleton rows have the minimum grade. A real row lies strictly
above that threshold, because a labeled real endpoint belongs to its
own path and the mass of that path is even. -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Model.Frame Augment Peel
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem footprint_band (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    footprint t x y = band t s (project s t x y) ∪
      (spent (t.path x ++ t.path y)).image (unitRow n N) := by
  let v := project s t x y
  let Z := Blocks.active A s
  let W := Z \ spent (t.path x ++ t.path y)
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  obtain ⟨sub,two⟩ := hit_spent hs bound hit
  have size : v.card = s.card + 1 := (hit_shape hs bound hit).1
  have dim : 2*v.card + W.card = r := by
    have card : W.card = Z.card - 2 := by unfold W; rw [card_sdiff_of_subset sub,two]
    have := card_le_card sub
    have := h.2
    unfold Z at *
    omega
  let e := Fintype.equivOfCardEq ((dimensions (t := v) h (show W ⊆ Z from sdiff_subset)).mpr dim)
  have eq := log.band_vertices e
  rw [show Blocks.active A s \ W = _ from Finset.sdiff_sdiff_eq_self sub] at eq
  exact (hit_footprint hs bound hit log e).symm.trans eq

theorem input_oriented (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let P := (c.frozen t j).positivePart
    P.Oriented c.base (footprint t x y) ∧
      levels s t j x y = P.grade c.base (footprint t x y) := by
  intro c P
  obtain ⟨M,m,nz⟩ := hit_matches hs bound hit
  obtain ⟨B,_,_,_,all⟩ := hit_cut_profile hs bound hit
  have st := (hit_frozen_input hs bound hit).2.2.2.1
  constructor
  · refine ⟨fun _ h => (mem_filter.mp h).2,?_⟩
    intro H hh
    obtain ⟨_,_,_,_,p⟩ := all H hh
    obtain ⟨⟨e,⟨me,cr⟩,_⟩,q⟩ := p M m nz
    rw [(q e me cr).2.2]
    split <;> simp
  · have out : ∀ H ∈ P.cuts, ∀ z ∈ (spent (t.path x ++ t.path y)).image (unitRow n N),
        z ∉ H := by
      intro H hh z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact st.outside H (mem_filter.mp hh).1 _ (by
        have active := (hit_spent hs bound hit).1 hi
        simp [unitRow,setup,active])
    rw [footprint_band hs bound hit,Chart.grade_union c.base out,levels,hit_roots hs bound hit]

theorem input_level (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (z : Vertex n r (N+1)) :
    let c := setup s (Blocks.active A s) N
    let P := (c.frozen t j).positivePart
    0 ≤ P.level z ∧ (c.real z = true → 0 < P.level z) := by
  intro c P
  change 0 ≤ Model.Status.price j (c.status t z) ∧
    (c.real z = true → 0 < Model.Status.price j (c.status t z))
  have d := outer_data hs bound hit
  by_cases l : t.labeled z = true
  · have eq : c.status t z = .old (c.height t z) := by simp [Config.status,l]
    rw [eq,Model.Status.price]
    refine ⟨by omega,fun real => ?_⟩
    have m := List.mem_filter.mpr ⟨d.forest.walks.last l,real⟩
    have pos := List.length_pos_of_mem m
    have mass : (List.filter c.real (t.path z)).length = 2*c.height t z := d.core.mass _ l
    omega
  · by_cases p : t.known z = true
    · have le : c.height t (t.parent z) ≤ j :=
        (hit_frozen_input hs bound hit).2.2.2.2.age z ⟨p,Bool.eq_false_iff.mpr l⟩
      simp only [Config.status,l,p,Bool.false_eq_true,↓reduceIte,Model.Status.price]
      omega
    · have input : z ∉ c.input → c.real z ≠ true := by
        rintro out real
        cases z with
        | inl i => exact out (mem_input i.1 i.2)
        | inr i => cases real
      simp only [Config.status,l,p,Bool.false_eq_true,↓reduceIte]
      split
      · simp only [Model.Status.price]; omega
      · next no => simp [Model.Status.price,input no]

end UMP.HI.Reverse
