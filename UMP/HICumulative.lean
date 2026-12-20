import UMP.HIHitWork

/-! # Cumulative validation in a single terminal dictionary

The current selection can differ from the one used to open the chart.
Only the original singleton set is needed for all subsequent completions.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Augment Peel
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


def Retained (A : PairMatrix F r n) (s u : UMP.Selection n) : Prop :=
  ∃ W ⊆ Blocks.active A s, Completed A u W

theorem retained_start (hs : Independent A s) : Retained A s s :=
  ⟨_,Subset.refl _,(Certified.table_spec hs).1⟩

theorem Retained.next (h : Retained A s u) (g : Shortest A u v) : Retained A s v := by
  obtain ⟨W,sub,base⟩ := h
  obtain ⟨D,inc,done,_⟩ := shortest_completed base g
  exact ⟨D,inc.trans sub,done⟩

theorem cumulative_free (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (inc : s.card ≤ v.card) (fit : 2*v.card ≤ r) :
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    (Retained A s v ↔ Free (fun x y => t.A y x) C R ∧ Free t.A U C) ∧
      R.card ≤ C.card ∧ C.card ≤ U.card ∧ U.card ≤ r + 2*n := by
  intro R C U
  let Z := Blocks.active A s
  let d := 2*v.card - 2*s.card
  have base : 2*s.card + Z.card = r := (Certified.table_spec hs).1.2
  have le : d ≤ Z.card := by unfold d; omega
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq le
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨dim,cols,_⟩ := band_dimensions hs bound hit sub (v := v) (by unfold d at sz; omega)
  have balance : R.card + d = C.card := sz ▸ cols
  have count : U.card = R.card + Z.card := by
    unfold U
    rw [hit_roots hs bound hit,card_union_of_disjoint log.band_disjoint,
      card_image_of_injective _ unitRow_inj]
  constructor
  · unfold U
    rw [hit_roots hs bound hit,← extra_rows unitRow_inj log.band_disjoint balance]
    constructor
    · rintro ⟨W,sw,done⟩
      have size : 2*v.card + W.card = r := done.2
      have wd : (Z \ W).card = d := by
        rw [card_sdiff_of_subset sw]
        unfold d
        have key : (Blocks.active A s).card = 2*v.card + W.card - 2*s.card := by rw [size.trans base.symm,Nat.add_sub_cancel_left]
        rw [key,Nat.add_comm _ W.card,Nat.add_sub_assoc (Nat.mul_le_mul_left 2 inc),Nat.add_sub_cancel_left]
      have eq : 2*v.card = 2*s.card + (Z \ W).card := by omega
      refine ⟨Z \ W,sdiff_subset,wd,(band_dimensions hs bound hit sdiff_subset eq).2.2.mpr ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self sw]
    · rintro ⟨T,st,te,free⟩
      have eq : 2*v.card = 2*s.card + T.card := by unfold d at te; omega
      exact ⟨_,sdiff_subset,(band_dimensions hs bound hit st eq).2.2.mp free⟩
  · have steps := (metered_input hs bound k).2.2.2.2.1
    rw [hit] at steps
    obtain ⟨m,_,used,lim⟩ := steps
    have cap : t.used ≤ 2*n := used.trans ((Nat.le_add_right _ _).trans lim)
    have small := card_le_card (sdiff_subset : s \ v ⊆ s)
    change R.card = _ at dim
    omega

theorem cumulative_test (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (inc : s.card ≤ v.card) (fit : 2*v.card ≤ r) :
    let z := localTest s t v
    (z.1 = true ↔ Retained A s v) ∧ z.2 ≤ gaussianLimit r n := by
  let R := required t s v
  let C := incoming t s v
  let U := R ∪ (liveRoots t).image (unitRow n N)
  obtain ⟨iff,rc,cu,cap⟩ := cumulative_free hs bound hit inc fit
  have a := solve_spec serial serial_inj (fun x y => t.A y x) C R
  have b := solve_spec serial serial_inj t.A U C
  have cost := Nat.add_le_add a.2 b.2
  have lim : (Peel.solve serial serial_inj (fun x y => t.A y x) C R).2 +
      (Peel.solve serial serial_inj t.A U C).2 ≤ gaussianLimit r n := by
    apply cost.trans
    apply Nat.add_le_add
    · exact Nat.mul_le_mul ((card_le_card (rest_spec _ _ _).1).trans
        (rc.trans (cu.trans cap))) (gaussianLimit_mono _ _ (cu.trans cap))
    · exact Nat.mul_le_mul ((card_le_card (rest_spec _ _ _).1).trans
        (cu.trans cap)) (gaussianLimit_mono _ _ cap)
  simp only [localTest]
  rw [iff,← a.1,← b.1]
  split
  · next ok => rw [and_iff_right ok]; exact ⟨Iff.rfl,lim⟩
  · next no => exact ⟨⟨fun h => (by cases h),fun h => (no h.1).elim⟩,
      (Nat.le_add_right _ _).trans lim⟩

end UMP.HI.Reverse
