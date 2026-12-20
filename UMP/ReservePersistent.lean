import UMP.ReserveTight
import UMP.Layers

/-!
# Permanently retiring a failed deletion in one phase

After a shortest exchange, a label that can now be dropped at the same
distance could already have been dropped before the exchange. The two
witnesses need not agree on any other label.
-/

namespace UMP.Reserve
open Finset Layers
open scoped symmDiff
variable {F : Type} [Field F] {r n a k : ℕ} {s t u : Selection n}
    {A : PairMatrix F r n} {j : Fin n}

theorem tight_drop (hs : Ready A a s) (ht : Independent A t)
    (hc : t.card = s.card + k) (hd : distance s t = k * (2*a+1))
    (hj : j ∈ s \ t) : ∃ v, Gain A s v ∧ distance s v = 2*a+1 ∧ j ∉ v := by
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
  exact ⟨_,ha,heq.trans hv, fun h =>
    disjoint_left.mp hx hj ((mem_union.mp h).resolve_left hjv)⟩

theorem next_ready (hs : Ready A a s) (ht : Gain A s t) (hd : distance s t = 2*a+1) :
    Ready A a t :=
  ⟨ht.1,fun _ g =>
    hd.ge.trans (nondecreasing hs.1 ⟨ht,fun _ h => hd.le.trans (hs.2 _ h)⟩ g)⟩

theorem persistent (hs : Ready A a s) (ht : Gain A s t) (hd : distance s t = 2*a+1)
    (hu : Gain A t u) (he : distance t u = 2*a+1) (hj : j ∈ t \ u) :
    ∃ v, Gain A s v ∧ distance s v = 2*a+1 ∧ j ∈ s \ v := by
  have hshort : Shortest A s t := ⟨ht,fun _ h => hd.le.trans (hs.2 _ h)⟩
  have hp := Phase.openAt hs.1 hshort
  rw [hd] at hp
  have hh := (consecutive hp ht hd).2.1
  obtain ⟨hn,hp',_⟩ := consecutive hh hu he
  have hjs : j ∈ s := by
    by_contra hj'
    rw [Finset.symmDiff_def,Finset.symmDiff_def] at hn
    exact disjoint_left.mp hn
      (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hj'⟩)) (mem_union_left _ hj)
  obtain ⟨v,g,e,hnv⟩ := tight_drop hs hu.1 hp'.count hp'.exactDist
    (mem_sdiff.mpr ⟨hjs,(mem_sdiff.mp hj).2⟩)
  exact ⟨v,g,e,mem_sdiff.mpr ⟨hjs,hnv⟩⟩

end UMP.Reserve
