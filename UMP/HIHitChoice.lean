import UMP.HIHitBand

/-! # All completions by two old singleton rows on the hit table -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Augment Peel

def project (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (x y : Vertex n r (N+1)) :=
  s ∆ UMP.Reserve.names (t.path x ++ t.path y)

theorem band_dimensions (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {D : Finset (Fin r)}
    (sub : D ⊆ Blocks.active A s) {v : UMP.Selection n}
    (size : 2*v.card = 2*s.card + D.card) :
    let R := required t s v
    let C := incoming t s v
    R.card = 2*(s \ v).card + t.used ∧ R.card + D.card = C.card ∧
    (Free t.A (R ∪ D.image (unitRow n N)) C ↔ Completed A v (Blocks.active A s \ D)) := by
  intro R C
  let Z := Blocks.active A s
  let W := Z \ D
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have init : Starts h (embed n r (N+1)) (chartAt A s N) := by
    rw [chartAt_eq h]
    exact starts_padded h
  have hr := log.chain.realizes init
  have sw : W ⊆ Z := sdiff_subset
  have dim : 2*v.card + W.card = r := by
    have card : W.card = Z.card - D.card := by unfold W; rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    have := h.2
    unfold Z at *
    omega
  let e := Fintype.equivOfCardEq ((dimensions (t := v) h sw).mpr dim)
  have he := log.chain.separate.names embed_injective
  let L := place he (Dictionary.view e (side ps))
  have b := chart_sides hr (history_core _ (hit_data hs bound hit).1).bi he e
  have all : L.vertices = band t s v ∪ D.image (unitRow n N) := by
    have eq : Z \ W = D := Finset.sdiff_sdiff_eq_self sub
    have a := log.band_vertices e
    rw [eq] at a
    exact a
  obtain ⟨rows,cols⟩ := split_band all b.1 b.2
  constructor
  · have count : #(univ.image L.row) = (removed s v Z W).card + ps.length := by
      rw [card_image_of_injective _ L.row_injective,card_univ,Fintype.card_sum,
        Fintype.card_coe,Fintype.card_fin]
    rw [rows,card_union_of_disjoint log.band_disjoint,card_image_of_injective _ unitRow_inj,
      removal_count,show Z \ W = D from Finset.sdiff_sdiff_eq_self sub] at count
    have := log.used
    unfold R
    omega
  constructor
  · have size : #(univ.image L.row) = #(univ.image L.col) := by
      rw [card_image_of_injective _ L.row_injective,card_image_of_injective _ L.col_injective]
    rw [rows,cols,card_union_of_disjoint log.band_disjoint,
      card_image_of_injective _ unitRow_inj] at size
    exact size
  · have eq := (free_minor (B := t.A) L).trans (hr.exchange_iff e sw)
    rw [rows,cols] at eq
    exact eq

theorem hit_choice_size (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {D : Finset (Fin r)}
    (sub : D ⊆ Blocks.active A s) (two : D.card = 2) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    R.card = 2*j + t.used ∧ R.card + 2 = C.card ∧
    (Free t.A (R ∪ D.image (unitRow n N)) C ↔ Completed A v (Blocks.active A s \ D)) := by
  intro v R C
  have size : v.card = s.card + 1 := (hit_shape hs bound hit).1
  obtain ⟨dim,h⟩ := band_dimensions hs bound hit sub (v := v) (by omega)
  refine ⟨?_,by rw [two] at h; exact h⟩
  have dist : (s \ v).card + (v \ s).card = 2*j+1 := (hit_shape hs bound hit).2
  have a := card_sdiff_add_card_inter s v
  have b := card_sdiff_add_card_inter v s
  rw [inter_comm] at b
  change (required t s v).card = _
  omega

theorem hit_choice (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {D : Finset (Fin r)}
    (sub : D ⊆ Blocks.active A s) (two : D.card = 2) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    R.card + 2 = C.card ∧
    (Free t.A (R ∪ D.image (unitRow n N)) C ↔ Completed A v (Blocks.active A s \ D)) := by
  exact (hit_choice_size hs bound hit sub two).2

theorem hit_complete_iff (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    Independent A v ↔ ∃ D ⊆ Blocks.active A s, D.card = 2 ∧
      Free t.A (required t s v ∪ D.image (unitRow n N)) (incoming t s v) := by
  intro v
  constructor
  · intro hv
    obtain ⟨size,dist⟩ := hit_shape hs bound hit
    have g : Shortest A s v := ⟨⟨hv,size⟩,fun _ h => dist.le.trans ((hit_ready hs bound hit).2.2 _ h)⟩
    obtain ⟨h,_⟩ := Certified.table_spec hs
    obtain ⟨W,sub,complete,two⟩ := shortest_completed h g
    refine ⟨_,sdiff_subset,two,(hit_choice hs bound hit sdiff_subset two).2.mpr ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self sub]
  · rintro ⟨D,sub,two,free⟩
    exact ((hit_choice hs bound hit sub two).2.mp free).independent

end UMP.HI.Reverse
