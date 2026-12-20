import UMP.HIReverseInput
import UMP.HIReadMeter
import UMP.HIConstructStart

/-!
# Basis-first input and the prefix width for the actual paired instance
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Config Candidates Finset Augment Model
variable {F : Type} {r n N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}

def sides (n r N : ℕ) (w : UMP.Selection n) : List (Vertex n r (N+1)) :=
  (labels w).flatMap fun i => [.inl (i,false),.inl (i,true)]

theorem sides_size (w : UMP.Selection n) :
    (sides n r N w).length = 2*w.card := by
  rw [← length_labels w]
  unfold sides
  induction labels w with
  | nil => simp
  | cons i is ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at *; omega

theorem input_eq : (setup s Z N).input = sides n r N s ++ sides n r N sᶜ := by
  simp only [setup,List.flatMap_append,sides]

theorem input_size : (setup s Z N).input.length = 2*n := by
  rw [input_eq,List.length_append,sides_size,sides_size,card_compl,Fintype.card_fin]
  have h : s.card ≤ n := by simpa using card_le_univ s
  omega

theorem root_size : (setup s Z N).roots.length = Z.card := by
  rw [setup]
  dsimp only
  rw [List.length_map]
  exact length_labels Z

theorem side_iff (x : Vertex n r (N+1)) (hx : x ∈ sides n r N s) :
    ∃ i ∈ s, ∃ b, x = .inl (i,b) := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
  refine ⟨i,mem_labels.mp hi,?_⟩
  rcases List.mem_cons.mp h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,List.mem_singleton.mp h⟩

theorem second_side {x : Vertex n r (N+1)} (hx : x ∈ sides n r N sᶜ) :
    (setup s Z N).base x = false := by
  obtain ⟨i,hi,b,rfl⟩ := side_iff _ hx
  simp [setup,mem_compl.mp hi]

theorem sorted : (setup s Z N).Sorted (2*s.card + Z.card) := by
  intro j x hj hx
  rw [input_eq] at hj
  by_cases h : j < (sides n r N s).length
  · rw [sides_size] at h
    omega
  rw [List.getElem?_append_right (le_of_not_gt h)] at hj
  have he := second_side (Z := Z) (List.mem_of_getElem? hj)
  exact (Bool.noConfusion (he.symm.trans hx))

theorem root_side {x : Vertex n r (N+1)} (hx : x ∈ (setup s Z N).roots) :
    (setup s Z N).base x = true ∧ (setup s Z N).real x = false := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨rfl,rfl⟩

theorem initial_parts (M : Vertex n r (N+1) → Vertex n r (N+1) → F) :
    let c := setup s Z N
    (part c.base 0 (c.start M).pool).card ≤ 2*s.card + Z.card ∧
    (part c.base 1 (c.start M).pool).card ≤ c.input.length := by
  let c := setup s Z N
  let L := c.roots ++ sides n r N s
  have h : L.length = 2*s.card + Z.card := by
    rw [List.length_append,sides_size,root_size,Nat.add_comm]
  constructor
  · refine le_trans ?_ h.le
    apply le_trans _ (List.toFinset_card_le _)
    apply card_le_card
    intro x hx
    obtain ⟨hu,hb⟩ := mem_filter.mp hx
    apply List.mem_toFinset.mpr
    apply List.mem_append.mpr
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with hr|hi
    · exact Or.inl hr
    · rw [input_eq] at hi
      exact Or.inr ((List.mem_append.mp hi).resolve_right fun hf =>
        Bool.noConfusion ((second_side (Z := Z) hf).symm.trans (hb.mpr rfl)))
  · apply le_trans _ (List.toFinset_card_le _)
    apply card_le_card
    intro x hx
    obtain ⟨hu,hb⟩ := mem_filter.mp hx
    apply List.mem_toFinset.mpr
    apply (List.mem_append.mp (List.mem_toFinset.mp hu)).resolve_left
    intro hr
    exact Nat.one_ne_zero (hb.mp (root_side hr).1)

end UMP.HI.Reverse
