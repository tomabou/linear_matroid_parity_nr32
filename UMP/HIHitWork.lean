import UMP.HIPlainGain

/-! # Dimensions and Gaussian work of the local validator -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem local_sizes (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    R.card = 2*j + t.used ∧ C.card = R.card + 2 ∧
    U.card = R.card + (Blocks.active A s).card ∧ C.card ≤ U.card ∧ U.card ≤ r + 2*n := by
  intro v R C U
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨sub,two⟩ := hit_spent hs bound hit
  obtain ⟨size,dim,_⟩ := hit_choice_size hs bound hit sub two
  have eq : U.card = R.card + (Blocks.active A s).card := by
    unfold U
    rw [hit_roots hs bound hit,card_union_of_disjoint log.band_disjoint,
      card_image_of_injective _ unitRow_inj]
  have roots := card_le_card sub
  refine ⟨size,dim.symm,eq,?_,?_⟩
  · change R.card+2 = C.card at dim
    omega
  · have steps := (metered_input hs bound k).2.2.2.2.1
    rw [hit] at steps
    obtain ⟨m,_,used,lim⟩ := steps
    have cap : t.used ≤ 2*n := used.trans ((Nat.le_add_right _ _).trans lim)
    have gain : v.card = s.card + 1 := (hit_shape hs bound hit).1
    have dist : (s \ v).card + (v \ s).card = 2*j+1 := (hit_shape hs bound hit).2
    have a := card_sdiff_add_card_inter s v
    have b := card_sdiff_add_card_inter v s
    rw [inter_comm] at b
    have base := (Certified.table_spec hs).1.2
    change R.card = 2*j + t.used at size
    omega

def validate (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (v : UMP.Selection n) : Bool × ℕ :=
  if t.used = 0 then (true,0) else localTest s t v

theorem gaussianLimit_mono (p d : ℕ) (h : p ≤ d) :
    2*p*p + 3*p + 1 ≤ 2*d*d + 3*d + 1 := by gcongr

def gaussianLimit (r n : ℕ) :=
  let d := r + 2*n
  d * (2*d*d + 3*d + 1) + d * (2*d*d + 3*d + 1)

theorem validate_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    (validate s t v).1 = rankTest A v := by
  intro v
  rw [← accept_eq hs bound hit]
  unfold validate accept
  split <;> rfl

theorem validate_work (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (validate s t (project s t x y)).2 ≤ gaussianLimit r n := by
  obtain ⟨_,dim,_,le,cap⟩ := local_sizes hs bound hit
  rw [validate]
  split
  · exact Nat.zero_le _
  · refine (local_spec hs bound hit).2.trans ?_
    have rc := le.trans cap
    apply Nat.add_le_add
    · apply Nat.mul_le_mul _ (gaussianLimit_mono _ _ rc)
      exact (card_le_card (Peel.rest_spec _ _ _).1).trans (by omega)
    · exact Nat.mul_le_mul ((card_le_card (Peel.rest_spec _ _ _).1).trans rc)
        (gaussianLimit_mono _ _ cap)

end UMP.HI.Reverse
