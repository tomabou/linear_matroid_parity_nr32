import UMP.HIWave
import UMP.ReserveTight
import UMP.Layers

/-! # A shortest first step inside the interval between the two selections

Retain both inclusions obtained in the contraction argument of Reserve.tight_drop.
-/

namespace UMP.HI.Horizon
open UMP.Reserve
open Finset Layers
open scoped symmDiff
variable {F : Type} [Field F] {r n a k : ℕ} {s t u : Selection n}
    {A : PairMatrix F r n} {j : Fin n}

theorem first_drop (hs : Ready A a s) (ht : Independent A t)
    (hc : t.card = s.card + k) (hd : distance s t = k * (2*a+1))
    (hj : j ∈ s \ t) : ∃ v, Gain A s v ∧ distance s v = 2*a+1 ∧ j ∉ v ∧ s ∩ t ⊆ v ∧ v ⊆ s ∪ t := by
  let w := s ∩ t
  let x := s \ t
  let y := t \ s
  have hx : Disjoint x w := disjoint_sdiff_inter s t
  have hy : Disjoint y w := by unfold w; rw [inter_comm]; exact disjoint_sdiff_inter t s
  have ex : x ∪ w = s := sdiff_union_inter s t
  have ey : y ∪ w = t := by unfold w; rw [inter_comm]; exact sdiff_union_inter t s
  obtain ⟨B,hB⟩ := contract (hs.1.subset (show w ⊆ s from inter_subset_left))
  have hb := (hB x hx).mpr (by rw [ex]; exact hs.1)
  have hb' := (hB y hy).mpr (by rw [ey]; exact ht)
  have hxy : Disjoint x y := (sdiff_disjoint : Disjoint (s \ t) t).mono_right sdiff_subset
  have hxy' : Disjoint (x ∪ y) w := disjoint_union_left.mpr ⟨hx,hy⟩
  have h1 : x.card + w.card = s.card := card_sdiff_add_card_inter s t
  have h2 : y.card + w.card = t.card := by
    rw [← card_union_of_disjoint hy,ey]
  have h3 : x.card + y.card = k * (2*a) + k := by
    rw [Nat.mul_add,Nat.mul_one] at hd
    exact hd
  rw [← Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc] at h3
  obtain ⟨C,hC,hC',hspan,hl⟩ := project_comparison hb hb' (by omega)
  have he : x.card = (y.card - x.card)*a := by rw [show y.card-x.card = k by omega]; omega
  have lift {v} (g : Gain C x v) (hsub : v ⊆ x ∪ y) :
      Gain A s (v ∪ w) ∧ distance s (v ∪ w) = distance x v := by
    have gl := lift_gain hB hx (hxy'.mono_left hsub) (u := v) ⟨hl v g.1,g.2⟩
    rwa [ex] at gl
  have hshort (v) (g : Gain C x v) (hsub : v ⊆ x ∪ y) : 2*a+1 ≤ distance x v := by
    obtain ⟨hv,heq⟩ := lift g hsub
    rw [← heq]; exact hs.2 _ hv
  obtain ⟨v,g,hv,hjv,hv'⟩ := tight_span hC hC' hspan hxy he hshort j hj
  obtain ⟨ha,heq⟩ := lift g hv'
  refine ⟨v ∪ w,ha,heq.trans hv,fun h =>
    disjoint_left.mp hx hj ((mem_union.mp h).resolve_left hjv),subset_union_right,?_⟩
  exact union_subset (hv'.trans (union_subset_union sdiff_subset sdiff_subset))
    (inter_subset_left.trans subset_union_left)

end UMP.HI.Horizon
