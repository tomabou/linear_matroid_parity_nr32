import UMP.ReserveProjection
import UMP.Candidates

/-!
# A bounded pool of actual incoming labels

Group only the available labels by their low key. The zero key can
never participate. For each remaining key we keep at most 2a+2
pivots of the projected other columns. These pivots need not be the
same for two different choices of the deleted labels.
-/

namespace UMP.Reserve
open Dictionary Augment Cover Finset Candidates Module Submodule

abbrev Key (F : Type) {n : ℕ} (x : Selection n) := ↥x × Bool → F

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s x u t : Selection n} {Z : Finset (Fin r)} {j : Fin n}

def group (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) (k : Key F x) :=
  u.filter (fun j => key M hx j = k)

def bucket (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) (k : Key F x) :=
  trim (Binary.rows x Z) (vector M hx) (2*x.card+2) (labels (group M hx u k))

def colors (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) :=
  (u.image (key M hx)).erase 0

def pool (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) : Selection n :=
  (colors M hx u).biUnion (fun k => (bucket M hx u k).toFinset)

theorem bucket_sub (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n)
    (k : Key F x) {j : Fin n} (hj : j ∈ bucket M hx u k) :
    j ∈ u ∧ key M hx j = k := by
  exact mem_filter.mp (mem_labels.mp ((trim_spec _ _ _ _).1.subset hj))

theorem pool_sub (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) :
    pool M hx u ⊆ u := by
  intro j hj
  obtain ⟨k,_,hm⟩ := mem_biUnion.mp hj
  exact (bucket_sub M hx u k (List.mem_toFinset.mp hm)).1

theorem per_color (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) :
    (pool M hx u).card ≤ (colors M hx u).card * (2*x.card + 2) := by
  refine (card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _k ∈ colors M hx u, (2*x.card+2) := by
      exact Finset.sum_le_sum fun k _ =>
        (List.toFinset_card_le _).trans (trim_spec _ _ _ _).2
    _ = _ := by simp

theorem short [Fintype F] (M : Three.Data s Z F) (hx : x ⊆ s) (u : Selection n) :
    (pool M hx u).card ≤ (Fintype.card F ^ (2*x.card) - 1) * (2*x.card+2) := by
  apply (per_color M hx u).trans
  apply Nat.mul_le_mul_right
  have h : colors M hx u ⊆ (univ : Finset (Key F x)).erase 0 :=
    erase_subset_erase _ (subset_univ _)
  apply (card_le_card h).trans
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool,Nat.mul_comm]

theorem key_ne (h : Completed A s Z) (hx : x ⊆ s) (hb : Three.Blocked A s)
    (ht : s \ x ⊆ t) (hj : j ∉ s) (hj' : j ∉ t)
    (hi : Independent A (insert j t)) :
    key (fundamental h) hx j ≠ 0 := by
  let q := Three.choice (fundamental h)
  have hv := (stage_rank q hj' hi).1
  intro hz
  have hs : lower A q j ∈ space A (s \ x) := by
    rw [← project_ker h hx,LinearMap.mem_ker]
    unfold q
    rw [read_lower h hx hb hj,hz]
    funext i
    cases i <;> rfl
  have he : stage A q t j = space A t :=
    sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr (space_mono A ht hs))
  rw [he,space_rank (hi.subset (subset_insert j t))] at hv
  omega

/-- A replacement can always be chosen outside the other labels.
In particular the proof also works with a set of forbidden labels. -/
theorem choose_swap (h : Completed A s Z) (hx : x ⊆ s) (hb : Three.Blocked A s)
    (ht : s \ x ⊆ t) (hc : t.card ≤ (s \ x).card + x.card)
    (hu : ∀ i ∈ u, i ∉ s) (hj : j ∈ u) (hj' : j ∉ t)
    (hi : Independent A (insert j t)) :
    ∃ i ∈ pool (fundamental h) hx u, i ∉ t ∧ Independent A (insert i t) := by
  let M := fundamental h
  let q := Three.choice M
  let k := key M hx j
  let U := stage A q t j
  have hk : k ∈ colors M hx u :=
    mem_erase.mpr ⟨key_ne h hx hb ht (hu j hj) hj' hi,mem_image_of_mem _ hj⟩
  obtain ⟨hr,ho⟩ := stage_rank q hj' hi
  have hl : LinearMap.ker (project h hx) ≤ U := by
    rw [project_ker h hx]
    exact (space_mono A ht).trans le_sup_left
  have hd : finrank F U < finrank F (LinearMap.ker (project h hx)) + (2*x.card+2) := by
    rw [project_ker h hx,space_rank (h.independent.subset sdiff_subset)]
    unfold U
    omega
  have witness : ∃ i ∈ bucket M hx u k, upper A q i ∉ U := by
    by_contra! hh
    have he := trim_hits (Binary.rows x Z) Binary.rows_full (upper A q)
      (project h hx) U hl (2*x.card+2) hd (labels (group M hx u k)) hh
    exact ho (he j (mem_labels.mpr (mem_filter.mpr ⟨hj,rfl⟩)))
  obtain ⟨i,hil,hiu⟩ := witness
  obtain ⟨hii,he⟩ := bucket_sub _ _ _ _ hil
  refine ⟨i,mem_biUnion.mpr ⟨k,hk,List.mem_toFinset.mpr hil⟩,?_⟩
  exact swap q hj' hi (space_mono A ht (same_key h hx hb (hu i hii) (hu j hj) he)) hiu

end UMP.Reserve
