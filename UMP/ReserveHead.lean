import UMP.ReserveSearch

/-!
# Shortlists with one prescribed deletion

The head is a deleted original label. The remaining deletions range
over a supplied subset. For each such set the representative pool
is constructed afresh. Replacing the incoming labels preserves the
entire deletion set, including the prescribed head.
-/

namespace UMP.Reserve
open Dictionary Cover Finset Candidates

variable {F : Type} [Field F] [DecidableEq F] {r n a : ℕ}
    {A : PairMatrix F r n} {s t xs x : Selection n} {j : Fin n}

/-- Evaluate the packed dictionary once before scanning the suffix. -/
@[noinline] def onTable {Z : Finset (Fin r)} (T : Stored.Packed F s Z)
    (xs : Selection n) (j : Fin n) (a : ℕ) :
    List (Selection n) :=
  if j ∈ s then
    (picks ((s ∩ xs).erase j) a).flatMap fun x =>
      incoming (Stored.unpack T) ∅ (a+1) (insert j x)
  else []

def atHead (A : PairMatrix F r n) (s xs : Selection n) (j : Fin n) (a : ℕ) :=
  onTable (Guarded.packAt A s (Blocks.active A s)) xs j a

theorem atHead_eq (A : PairMatrix F r n) (s xs : Selection n) (j : Fin n) (a : ℕ) :
    atHead A s xs j a =
      if j ∈ s then
        (picks ((s ∩ xs).erase j) a).flatMap fun x =>
          incoming (Blocks.table A s) ∅ (a+1) (insert j x)
      else [] := rfl

private theorem head_drop (hj : j ∈ s) (hx : x ∈ picks ((s ∩ xs).erase j) a) :
    insert j x ⊆ s ∧ (insert j x).card = a+1 ∧ insert j x ⊆ insert j xs := by
  obtain ⟨h,hc⟩ := mem_picks.mp hx
  have sub := h.trans (erase_subset _ _)
  have n : j ∉ x := fun e => notMem_erase _ _ (h e)
  exact ⟨insert_subset hj (sub.trans inter_subset_left),
    (card_insert_of_notMem n).trans (congrArg (· + 1) hc),
    insert_subset_insert j (sub.trans inter_subset_right)⟩

private theorem dropped {z : Selection n} (hx : x ⊆ s) (hz : z ⊆ sᶜ \ ∅) :
    s \ ((s \ x) ∪ z) = x := by
  ext i
  have u (a : i ∈ x) := hx a
  have v (a : i ∈ z) := mem_compl.mp (mem_sdiff.mp (hz a)).1
  simp only [mem_union,mem_sdiff]
  tauto

theorem head_subset (ht : t ∈ atHead A s xs j a) :
    t ∈ Reserve.layer (Blocks.table A s) ∅ (a+1) ∧
    j ∈ s \ t ∧ s \ t ⊆ insert j xs := by
  rw [atHead_eq] at ht
  split at ht
  · next hj =>
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨hs,hc,sub⟩ := head_drop hj hx
    refine ⟨List.mem_flatMap.mpr ⟨insert j x,mem_picks.mpr ⟨by simpa using hs,hc⟩,hm⟩,?_⟩
    rw [incoming,dite_eq_left hs] at hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    rw [dropped hs ((mem_picks.mp hz).1.trans (pool_sub _ _ _))]
    exact ⟨mem_insert_self _ _,sub⟩
  · simp at ht

theorem head_sound (ht : t ∈ atHead A s xs j a) (hi : Independent A t) :
    Gain A s t ∧ distance s t = 2*(a+1)+1 ∧ j ∈ s \ t := by
  obtain ⟨hm,hj,_⟩ := head_subset ht
  obtain ⟨hc,hd,_⟩ := mem_restricted.mp (subset _ _ _ _ hm)
  exact ⟨⟨hi,hc⟩,hd,hj⟩

theorem head_complete_drops (hs : Layers.Ready A (a+1) s) (ht : Gain A s t)
    (he : distance s t = 2*(a+1)+1) (hj : j ∈ s \ t) (hx : s \ t ⊆ insert j xs) :
    ∃ v ∈ atHead A s xs j a, Independent A v ∧ s \ v = s \ t := by
  have hc : (s \ t).card = a + 1 := by have := ht.length; omega
  have hy : (t \ s).card = (s \ t).card+1 := by unfold distance at he; omega
  have pick : (s \ t).erase j ∈ picks ((s ∩ xs).erase j) a := by
    apply mem_picks.mpr
    refine ⟨?_,by have := card_erase_add_one hj; omega⟩
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨(mem_sdiff.mp mem).1,
      (mem_insert.mp (hx mem)).resolve_left ne⟩⟩
  have hyu : t \ s ⊆ sᶜ \ ∅ := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_compl.mpr (mem_sdiff.mp hi).2,notMem_empty _⟩
  have hi : Independent A ((s \ (s \ t)) ∪ (t \ s)) := by
    have hk : s \ (s \ t) ∪ (t \ s) = t := by ext; simp only [mem_union,mem_sdiff]; tauto
    rw [hk]
    exact ht.1
  obtain ⟨h,hM⟩ := Certified.table_spec hs.1
  have hxs : s \ t ⊆ s := sdiff_subset
  obtain ⟨z,hz,hzc,hzi⟩ := replace_all h hxs (ready_blocked (by omega) hs)
    (fun _ h => mem_compl.mp (mem_sdiff.mp h).1) hyu hy hi
  refine ⟨_,?_,hzi,dropped hxs (hz.trans (pool_sub _ _ _))⟩
  rw [atHead_eq,ite_eq_left (mem_sdiff.mp hj).1]
  refine List.mem_flatMap.mpr ⟨_,pick,?_⟩
  rw [insert_erase hj,hM,incoming,dite_eq_left hxs]
  exact List.mem_map.mpr ⟨z,mem_picks.mpr ⟨hz,by omega⟩,rfl⟩

theorem head_complete (hs : Layers.Ready A (a+1) s) (ht : Gain A s t)
    (he : distance s t = 2*(a+1)+1) (hj : j ∈ s \ t) (hx : s \ t ⊆ insert j xs) :
    ∃ v ∈ atHead A s xs j a, Independent A v := by
  obtain ⟨v,hv,hi,_⟩ := head_complete_drops hs ht he hj hx
  exact ⟨v,hv,hi⟩

theorem head_count [Fintype F] (A : PairMatrix F r n) (s xs : Selection n)
    (j : Fin n) (a : ℕ) :
    (atHead A s xs j a).length ≤
      xs.card.choose a * (width (Fintype.card F) (a+1)).choose (a+2) := by
  rw [atHead_eq]
  split
  · next hj =>
    let X := picks ((s ∩ xs).erase j) a
    let N := (width (Fintype.card F) (a+1)).choose (a+2)
    let run := fun x => incoming (Blocks.table A s) ∅ (a+1) (insert j x)
    have each : ∀ x ∈ X, (run x).length ≤ N := by
      intro x hx
      obtain ⟨sub,hc,_⟩ := head_drop hj hx
      unfold run
      rw [incoming,dite_eq_left sub,List.length_map,length_picks]
      have hp := short (Blocks.table A s) sub (sᶜ \ ∅)
      rw [hc] at hp
      exact Nat.choose_le_choose _ hp
    have size : X.length ≤ xs.card.choose a := by
      unfold X
      rw [length_picks]
      exact Nat.choose_le_choose _ (card_le_card ((erase_subset _ _).trans inter_subset_right))
    refine le_trans (b := X.length * N) ?_ (Nat.mul_le_mul_right _ size)
    change (X.flatMap run).length ≤ X.length * N
    clear size
    clear_value X
    induction X with
    | nil => simp
    | cons x X ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ N]
      exact Nat.add_le_add (each x List.mem_cons_self)
        (ih fun y hy => each y (List.mem_cons_of_mem _ hy))
  · exact Nat.zero_le _

end UMP.Reserve
